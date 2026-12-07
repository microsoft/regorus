//! Store-bound owned DSL compilation and retained numeric decisions.

use crate::runtime::{MatchBudget, RuleRuntime, match_rlimit};
use alloc::sync::Arc;
use history_store::history::History;
#[cfg(verus_keep_ghost)]
use history_store::history::StoredHistory;
use history_store::record::Store;
use history_store::record::verify::{Snapshot, Transaction};
use history_store::store::Event as NumericEvent;
use history_syntax::Record;
use history_syntax::syntax::{RegexExpr, Rule, RuleMode};
use junco_core::errors::{CompileError, HistoryError};
use junco_core::flat::FlatPair;
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::verify::record_decision as decision;
#[cfg(verus_keep_ghost)]
use history_store::history::verify as raw;
#[cfg(verus_keep_ghost)]
use history_store::record::verify as books;
#[cfg(verus_keep_ghost)]
use junco_core::spec::semantics as dsl;
#[cfg(verus_keep_ghost)]
use junco_core::verify::{
    encoding, flatten as source,
    history_specs::{no_invariant_compile_failure, no_invariant_failure},
    record_language as language,
};
#[cfg(verus_keep_ghost)]
use verify::*;

/// Report the warning on stderr when available; no matching decision depends on it.
#[verus_verify(external_body)]
fn warn_match_cost(tail: &RegexExpr) {
    #[cfg(feature = "std")]
    std::eprintln!(
        "warning: Given rlimit is less than the potential cost of checking regex {tail:?}, this could fail at runtime"
    );
    #[cfg(not(feature = "std"))]
    let _ = tail;
}

#[cfg(verus_keep_ghost)]
pub mod verify {
    use super::*;
    verus! {
    broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
        junco_core::kernel::verify::group_kernel_views};

    pub tracked struct ObservedHistory {
        pub(crate) snapshot: raw::Snapshot,
        pub(crate) registration: books::HistoryRegistration,
    }

    pub open(crate) spec fn source_rule(compiled: CompiledRule) -> Rule {
        compiled.source@
    }

    /// Native store owner retained by this compiled rule.
    pub open(crate) spec fn compiled_store(compiled: CompiledRule) -> Arc<Store> {
        compiled.store
    }

    /// Encoding witnesses are retained without exposing their representation.
    pub closed spec fn compiled_snapshot_frame(before: CompiledRule, after: CompiledRule) -> bool {
        compiled_snapshot(after) == compiled_snapshot(before)
    }

    /// A failed decision retains the committed numeric cursor cache.
    pub open(crate) spec fn compiled_cursor_frame(before: CompiledRule, after: CompiledRule) -> bool {
        after.runtime.cursors@ == before.runtime.cursors@
    }

    pub open(crate) spec fn observation_matches(registry: vstd::resource::Loc, key: (usize, u64),
        events: Seq<junco_core::verify::history_specs::EventView>, observation: ObservedHistory) -> bool {
        observation.registration.id() == registry && observation.registration.key() == key.0
            && observation.registration.value() == observation.snapshot.id()
            && observation.snapshot.value().revision == key.1 as nat
            && observation.snapshot.value().events == events
    }

    pub open(crate) spec fn observations_wf(registry: vstd::resource::Loc,
        snapshots: crate::runtime::verify::HistorySnapshots,
        observations: Map<(usize, u64), ObservedHistory>) -> bool {
        snapshots.dom() == observations.dom()
            && forall|key: (usize, u64)| observations.contains_key(key) ==>
                observation_matches(registry, key, snapshots[key], observations[key])
    }

    /// Publishing an exact lifecycle observation also introduces closed snapshot compatibility.
    pub(crate) proof fn lemma_observations_insert(registry: vstd::resource::Loc,
        snapshots: crate::runtime::verify::HistorySnapshots, observations: Map<(usize, u64), ObservedHistory>,
        key: (usize, u64), events: Seq<junco_core::verify::history_specs::EventView>, observation: ObservedHistory)
        requires observations_wf(registry, snapshots, observations),
            observation_matches(registry, key, events, observation),
        ensures observations_wf(registry, snapshots.insert(key, events), observations.insert(key, observation)),
            crate::runtime::verify::snapshot_compatible(snapshots.insert(key, events), key.0, key.1, events),
    {
        assert forall|k: (usize, u64)| observations.insert(key, observation).contains_key(k) implies
            observation_matches(registry, k, snapshots.insert(key, events)[k], observations.insert(key, observation)[k]) by {
            if k != key {
                assert(observations.contains_key(k));
                assert(observation_matches(registry, k, snapshots[k], observations[k]));
            }
        }
        crate::runtime::verify::lemma_snapshot_compatible_intro(snapshots.insert(key, events), key.0, key.1, events);
    }

    pub open(crate) spec fn compiled_snapshot(compiled: CompiledRule) -> Snapshot { compiled.snapshot@ }

    pub open(crate) spec fn decision_transaction(compiled: CompiledRule) -> Transaction { compiled.transaction@ }

    pub open(crate) spec fn compiled_wf(compiled: CompiledRule) -> bool {
        let s = compiled_snapshot(compiled);
        let cap = compiled.store.capacity_spec();
        &&& books::store_wf(*compiled.store)
        &&& books::snapshot_wf(s, cap) && books::snapshot_published(books::registry_id(&compiled.store), s)
        &&& junco_core::flat::verify::structural_wf(compiled.template) && compiled.template.head@.len() == cap
        &&& compiled.mode == compiled.source@.mode && dsl::rule_wf(compiled.source@@)
        &&& history_syntax::spec::records::ty_le(dsl::rule_ty(compiled.source@@), junco_core::compile::registry_ty(s.fields))
        &&& language::compiled(compiled.source@, compiled.template, s.fields, s.book)
        &&& decision::runtime_represents(compiled.template, compiled.runtime)
        &&& observations_wf(books::registry_id(&compiled.store), compiled.runtime.snapshots@, compiled.observations@)
    }

    pub open(crate) spec fn constructed(compiled: CompiledRule, rule: Rule, store: Arc<Store>) -> bool {
        compiled_wf(compiled) && compiled.source@ == rule && compiled.store == store
            && compiled.runtime.cursors@ == Seq::<history_store::cache::HistoryCursor>::empty()
            && compiled.runtime.snapshots@ == Map::<(usize, u64), Seq<junco_core::verify::history_specs::EventView>>::empty()
    }

    /// Introduces decision readiness from actual rule and history constructors.
    pub proof fn lemma_constructed_decision(compiled: CompiledRule, rule: Rule,
        store: Arc<Store>, history: History)
        requires constructed(compiled, rule, store), raw::history_wf(history),
        ensures decision_requires(compiled, history), compiled_wf(compiled),
            source_rule(compiled) == rule, compiled_store(compiled) == store,
            books::store_wf(*store),
    {}

    pub open(crate) spec fn decision_requires(compiled: CompiledRule, history: History) -> bool {
        compiled_wf(compiled) && raw::history_wf(history)
    }

    /// Readiness is preserved when a well-formed history is paired with a retained rule.
    pub proof fn lemma_decision_requires(compiled: CompiledRule, history: History)
        requires compiled_wf(compiled), raw::history_wf(history),
        ensures decision_requires(compiled, history),
    {}

    /// Persistent observations agree with the history's body-maintained transition ledger.
    pub(crate) proof fn lemma_history_compatible(registry: vstd::resource::Loc,
        history: usize, stored: StoredHistory, snapshots: crate::runtime::verify::HistorySnapshots,
        tracked observations: &Map<(usize, u64), ObservedHistory>,
        tracked registration: &books::HistoryRegistration, tracked lifecycle: &raw::Lifecycle)
        requires observations_wf(registry, snapshots, *observations), lifecycle.wf(),
            registration.id() == registry, registration.key() == history,
            registration.value() == lifecycle.id(), lifecycle.state() == stored@,
        ensures crate::runtime::verify::snapshot_compatible(snapshots,
            history, stored.revision(), history_store::store::verify::events_view(raw::stored_events(&stored))),
    {
        history_store::history::lemma_stored_history_view(stored);
        let key = (history, stored.revision());
        if snapshots.contains_key(key) {
            assert(observations.contains_key(key));
            assert(observation_matches(registry, key, snapshots[key], observations[key]));
            let tracked observation = observations.tracked_borrow(key);
            books::registrations_agree(&observation.registration, registration);
            assert(observation.snapshot.id() == lifecycle.id());
            lifecycle.validate(&observation.snapshot);
            assert(observation.snapshot.value().revision == stored.revision() as nat);
            assert(observation.snapshot.value().events.is_prefix_of(
                history_store::store::verify::events_view(raw::stored_events(&stored))));
        }
        crate::runtime::verify::lemma_snapshot_compatible_intro(snapshots, history, stored.revision(),
            history_store::store::verify::events_view(raw::stored_events(&stored)));
    }

    pub open spec fn dsl_result(rule: Rule, history: History, candidate: Record,
        result: Result<Option<bool>, HistoryError>) -> bool {
        result matches Ok(answer) ==> answer == dsl::rule_evaluation(
            rule@, candidate, raw::raw_events(history))
    }

    /// Outcome of the ordered scan: the first violated source (`least_violation` in the semantics) or none
    /// (`policy_permits`).
    pub open spec fn ordered_result(sources: Seq<Rule>, history: History, candidate: Record,
        result: Result<Option<usize>, HistoryError>) -> bool {
        match result {
            Ok(Some(index)) => dsl::least_violation(dsl::rule_views(sources), candidate, raw::raw_events(history), index as int),
            Ok(None) => dsl::policy_permits(dsl::rule_views(sources), candidate, raw::raw_events(history)),
            Err(_) => true,
        }
    }

    /// A scan that violated no source permits the candidate (`policy_permits` over the views).
    pub proof fn lemma_no_violation_permits(sources: Seq<Rule>, candidate: Record, history: Seq<Record>)
        requires forall|j: int| 0 <= j < sources.len() ==> !dsl::rule_violated(sources[j]@, candidate, history),
        ensures dsl::policy_permits(dsl::rule_views(sources), candidate, history),
    {
        assert forall|i: int| 0 <= i < dsl::rule_views(sources).len() implies
            !dsl::rule_violated(dsl::rule_views(sources)[i], candidate, history) by {
            assert(dsl::rule_views(sources)[i] == sources[i]@);
        }
    }

    pub open spec fn compiled_sources(rules: Seq<CompiledRule>) -> Seq<Rule> {
        rules.map(|i: int, rule: CompiledRule| source_rule(rule))
    }

    pub open(crate) spec fn compiled_table_wf(rules: Seq<CompiledRule>, store: Arc<Store>) -> bool {
        books::store_wf(*store) && forall|i: int| 0 <= i < rules.len() ==>
            compiled_wf(rules[i]) && rules[i].store == store
    }

    pub open(crate) spec fn compiled_structure_frame(before: CompiledRule, after: CompiledRule) -> bool {
        compiled_wf(after) && source_rule(after) == source_rule(before)
            && after.store == before.store && after.mode == before.mode
            && after.template == before.template && compiled_snapshot(after) == compiled_snapshot(before)
    }

    pub open(crate) spec fn compiled_table_frame(before: Seq<CompiledRule>, after: Seq<CompiledRule>) -> bool {
        before.len() == after.len() && forall|i: int| 0 <= i < before.len() ==>
            compiled_structure_frame(before[i], after[i])
    }

    pub(crate) proof fn lemma_compiled_sources_frame(before: Seq<CompiledRule>, after: Seq<CompiledRule>)
        requires compiled_table_frame(before, after),
        ensures compiled_sources(before) == compiled_sources(after),
    {
        assert(compiled_sources(before) =~= compiled_sources(after));
    }

    pub(crate) proof fn lemma_compiled_mode_frame(before: Seq<CompiledRule>, after: Seq<CompiledRule>, index: int)
        requires compiled_table_frame(before, after), 0 <= index < before.len(),
        ensures after[index].mode_spec() == before[index].mode_spec(),
    { reveal(CompiledRule::mode_spec); }

    pub proof fn lemma_compiled_source_mode(compiled: CompiledRule, mode: RuleMode)
        requires compiled_wf(compiled), mode == compiled.mode_spec(),
        ensures mode == source_rule(compiled).mode,
    { reveal(CompiledRule::mode_spec); }

    pub proof fn lemma_dsl_violation(compiled: CompiledRule, history: History, candidate: Record,
        result: Result<Option<bool>, HistoryError>, mode: RuleMode)
        requires compiled_wf(compiled),
            dsl_result(source_rule(compiled), history, candidate, result), mode == compiled.mode_spec(),
        ensures result matches Ok(answer) ==> dsl::rule_violated(source_rule(compiled)@, candidate, raw::raw_events(history))
            == match answer { None => false, Some(accepted) => match mode {
                RuleMode::Require => !accepted, RuleMode::Forbid => accepted,
            } },
    {
        reveal(CompiledRule::mode_spec);
    }

    pub open spec fn construction_result(store: Arc<Store>, rule: Rule, tx: Transaction,
        result: Result<CompiledRule, CompileError>) -> bool {
        match result {
            Ok(c) => constructed(c, rule, store) && compiled_snapshot(c) == tx.after && dsl::rule_wf(rule@)
                && history_syntax::spec::records::ty_le(dsl::rule_ty(rule@), junco_core::compile::registry_ty(tx.after.fields)),
            Err(e) => source::compile_error(e, rule@, tx.before.fields, store.capacity_spec()),
        }
    }

    /// If this source fits the actual acquired environment, only operational errors remain.
    pub proof fn lemma_constructor_input_complete(store: Arc<Store>, rule: Rule, tx: Transaction,
        result: Result<CompiledRule, CompileError>)
        requires construction_result(store, rule, tx, result), dsl::rule_wf(rule@),
            history_syntax::spec::records::compatible(junco_core::compile::registry_ty(tx.before.fields), dsl::rule_ty(rule@)),
            (junco_core::compile::registry_names(tx.before.fields) + dsl::rule_fields(rule@)).len() <= store.capacity_spec(),
        ensures result is Ok || (result matches Err(CompileError::Runtime(e)) && dsl::resource_error(e)),
    {
        if let Err(e) = result {
            match e {
                CompileError::DuplicateHeadField { field } => {
                    let (i, j) = choose|i: int, j: int| 0 <= i < j < rule@.head.len()
                        && (#[trigger] rule@.head[i]).0 == field@ && (#[trigger] rule@.head[j]).0 == field@;
                    assert(rule@.head[i].0 != rule@.head[j].0);
                },
                CompileError::VariableFieldConflict { name } => {
                    let (i, j) = choose|i: int, j: int| 0 <= i < j < rule@.head.len()
                        && (#[trigger] rule@.head[i]).1 == history_syntax::spec::records::PatternView::Variable(name@)
                        && (#[trigger] rule@.head[j]).1 == history_syntax::spec::records::PatternView::Variable(name@);
                    assert(dsl::distinct_names(rule@.head[i].1, rule@.head[j].1));
                },
                _ => {},
            }
        }
    }

    pub open spec fn constructor_result(store: Arc<Store>, rule: Rule, result: Result<CompiledRule, CompileError>) -> bool {
        let empty = books::empty_snapshot(store.capacity_spec());
        &&& (result matches Ok(c) ==> constructed(c, rule, store))
        &&& no_invariant_compile_failure(result)
        &&& exists|tx: Transaction| books::transaction_frame(&*store, empty, empty, tx) && #[trigger] construction_result(store, rule, tx, result)
    }

    pub open(crate) spec fn decision_result(before: CompiledRule, after: CompiledRule,
        history: History, candidate: Record, result: Result<Option<bool>, HistoryError>) -> bool {
        let tx = decision_transaction(after);
        &&& compiled_structure_frame(before, after)
        &&& no_invariant_failure(result)
        &&& (result is Err ==> after.runtime.cursors@ == before.runtime.cursors@)
        &&& dsl_result(before.source@, history, candidate, result)
        &&& (result == Err(HistoryError::WrongHistoryOwner)) == !books::same_store_owner(before.store, raw::store_of(history))
        &&& result != Err(HistoryError::WrongHistoryOwner) ==> {
            &&& books::transaction_frame(&*before.store, compiled_snapshot(before), raw::history_snapshot(history), tx)
            &&& crate::spec::monitor::input_outcome(tx, candidate, result)
        }
    }

    pub proof fn lemma_decision_input_complete(before: CompiledRule, after: CompiledRule, history: History,
        candidate: Record, result: Result<Option<bool>, HistoryError>)
        requires decision_result(before, after, history, candidate, result), history_syntax::spec::records::record_wf(candidate),
            history_syntax::spec::records::compatible(junco_core::compile::registry_ty(decision_transaction(after).before.fields),
                history_syntax::spec::records::record_ty(candidate@)),
            (junco_core::compile::registry_names(decision_transaction(after).before.fields) + candidate@.dom()).len() <= compiled_store(before).capacity_spec(),
        ensures !(result matches Err(e) && dsl::input_error(e)),
    {}

    /// Eliminates a checked decision without revealing graphs, maps, or cursors.
    pub proof fn lemma_decision_result_facts(
        before: CompiledRule, after: CompiledRule, history: History,
        candidate: Record, result: Result<Option<bool>, HistoryError>)
        requires decision_result(before, after, history, candidate, result),
        ensures compiled_wf(after), compiled_structure_frame(before, after),
            source_rule(after) == source_rule(before), compiled_store(after) == compiled_store(before),
            compiled_snapshot_frame(before, after),
            result != Err(HistoryError::WrongHistoryOwner) ==>
                crate::spec::monitor::input_outcome(decision_transaction(after), candidate, result),
            no_invariant_failure(result),
            result is Err ==> compiled_cursor_frame(before, after),
            raw::history_wf(history) ==> decision_requires(after, history),
            (result == Err(HistoryError::WrongHistoryOwner))
                == !books::same_store_owner(compiled_store(before), raw::store_of(history)),
            dsl_result(source_rule(before), history, candidate, result),
            match result {
                Ok(answer) => answer == dsl::rule_evaluation(
                    source_rule(before)@, candidate, raw::raw_events(history)),
                Err(_) => true,
            },
    {}

    pub open(crate) spec fn numeric_result(template: FlatPair<u64>, request: history_store::store::Event,
        stored: StoredHistory, result: Result<Option<bool>, HistoryError>) -> bool {
        result matches Ok(answer) ==> match answer {
            None => crate::compile::verify::head_rejects(template, request),
            Some(accepted) => exists|bindings: junco_core::kernel::Bindings|
                crate::compile::verify::bindings_match(template, request, bindings)
                    && junco_core::verify::history_specs::event_wf(bindings@, bindings@.len())
                    && accepted == crate::compile::verify::source_regex(template, template.root as nat,
                        bindings@, history_store::store::verify::events_view(raw::stored_events(&stored))),
        }
    }

    pub(crate) proof fn lemma_record_result(compiled: CompiledRule, history: History, candidate: Record,
        request: NumericEvent, s: Snapshot, result: Result<Option<bool>, HistoryError>)
        requires compiled_wf(compiled), raw::history_wf(history), compiled.store == raw::store_of(history),
            books::snapshot_wf(s, compiled.store.capacity_spec()), books::snapshot_extends(compiled_snapshot(compiled), s),
            books::snapshot_extends(raw::history_snapshot(history), s), books::record_encoded(s, candidate@, request),
            encoding::event_representation(books::numeric_values(request), request@),
            numeric_result(compiled.template, request, *history.numeric(), result),
        ensures dsl_result(compiled.source@, history, candidate, result),
            result matches Ok(answer) ==> (answer == Some(true)) == junco_core::verify::history_specs::pair_lang(
                language::kernel_head(compiled.template), language::kernel_regex(compiled.template, compiled.template.root as nat),
                request@, (*history.numeric())@.events),
    {
        let old = compiled_snapshot(compiled);
        let word = raw::numeric_word(history);
        raw::lemma_history_word(history, s);
        history_store::history::lemma_stored_history_view(*history.numeric());
        language::rule_evaluation_pair_lang(compiled.source@, compiled.template, old.fields, old.book, s.fields, s.book,
            candidate, books::numeric_values(request), raw::raw_events(history), word, request@, (*history.numeric())@.events);
        assert forall|i: int| 0 <= i < word.len() implies (#[trigger] word[i]).len() == books::numeric_values(request).len() by {
            assert(language::record_encoded(s.fields, s.book, raw::raw_word(history)[i], word[i]));
        }
        crate::compile::verify::lemma_flat_head(compiled.template, books::numeric_values(request), request@);
        if let Ok(answer) = result {
            match answer {
                None => crate::compile::verify::lemma_head_rejects(compiled.template, request),
                Some(accepted) => {
                    let bindings = choose|bindings: junco_core::kernel::Bindings|
                        crate::compile::verify::bindings_match(compiled.template, request, bindings)
                            && junco_core::verify::history_specs::event_wf(bindings@, bindings@.len())
                            && accepted == crate::compile::verify::source_regex(compiled.template,
                                compiled.template.root as nat, bindings@,
                                history_store::store::verify::events_view(raw::stored_events(history.numeric())));
                    crate::compile::verify::lemma_bindings_match(compiled.template, request, bindings);
                    crate::compile::verify::lemma_flat_regex(compiled.template, compiled.template.root as nat,
                        books::numeric_values(request), request@, word,
                        history_store::store::verify::events_view(raw::stored_events(history.numeric())), bindings@);
                },
            }
        }
    }
    }
}

/// A rule owns one graph generation; all histories and constants share its store.
#[verus_verify]
pub struct CompiledRule {
    pub(crate) template: FlatPair<u64>,
    pub(crate) mode: RuleMode,
    pub(crate) store: Arc<Store>,
    pub(crate) runtime: RuleRuntime,
    #[cfg(verus_keep_ghost)]
    pub(crate) source: Ghost<Rule>,
    #[cfg(verus_keep_ghost)]
    pub(crate) snapshot: Ghost<Snapshot>,
    #[cfg(verus_keep_ghost)]
    pub(crate) transaction: Ghost<Transaction>,
    #[cfg(verus_keep_ghost)]
    pub(crate) observations: Tracked<Map<(usize, u64), ObservedHistory>>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl CompiledRule {
    pub closed spec fn mode_spec(&self) -> RuleMode { self.mode }
}
}

#[verus_verify]
impl CompiledRule {
    // Pointer comparison relates native identity to contents, never registry equality to identity.
    #[doc(hidden)]
    #[verus_verify]
    #[verus_verify(external_body)]
    #[verus_spec(result => ensures
        result == (junco_core::verify::history_assumptions::arc_identity(*left)
            == junco_core::verify::history_assumptions::arc_identity(*right)),
        result == books::same_store_owner(*left, *right),
        result ==> *left == *right && **left == **right)]
    pub fn same_owner(left: &Arc<Store>, right: &Arc<Store>) -> bool {
        Arc::ptr_eq(left, right)
    }

    /// Consume the source on every outcome using its iterative disposal path.
    #[verus_spec(result => requires books::store_wf(*store), ensures constructor_result(store, rule, result))]
    pub fn new(store: Arc<Store>, rule: Rule) -> Result<Self, CompileError> {
        let mut limits = store.limiter();
        Self::new_with_limits(store, rule, &mut limits, &mut ObservationWorld)
    }

    #[verus_spec(result => requires books::store_wf(*store), ensures constructor_result(store, rule, result))]
    pub(crate) fn new_with_limits<L: Limits>(
        store: Arc<Store>,
        rule: Rule,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<Self, CompileError> {
        proof! { books::lemma_empty_snapshot(&*store); }
        let (result, _tx) = Self::new_observed(
            store,
            rule,
            limits,
            world,
            verus_exec_expr! { Ghost(books::empty_snapshot(store.capacity_spec())) },
        );
        result
    }

    #[verus_spec(out => requires books::store_wf(*store), books::snapshot_published(books::registry_id(&*store), prior@),
        ensures books::transaction_frame(&*store, prior@, prior@, out.1@), construction_result(store, rule, out.1@, out.0))]
    pub(crate) fn new_observed<L: Limits>(
        store: Arc<Store>,
        rule: Rule,
        limits: &mut L,
        world: &mut ObservationWorld,
        prior: Ghost<Snapshot>,
    ) -> (Result<Self, CompileError>, Ghost<Transaction>) {
        Self::construct(store, rule, cfg!(feature = "cache"), limits, world, prior)
    }

    #[verus_spec(out => requires books::store_wf(*store), books::snapshot_published(books::registry_id(&*store), prior@),
        ensures books::transaction_frame(&*store, prior@, prior@, out.1@), construction_result(store, rule, out.1@, out.0))]
    fn construct<L: Limits>(
        store: Arc<Store>,
        rule: Rule,
        precompile: bool,
        limits: &mut L,
        world: &mut ObservationWorld,
        prior: Ghost<Snapshot>,
    ) -> (Result<Self, CompileError>, Ghost<Transaction>) {
        proof_decl! { let ghost source = rule; }
        let owner = history_store::record::borrow_store(&store);
        let (lowered, tx) = owner.lower_observed(&rule, limits, world, prior, prior);
        let (mode, template) = match lowered {
            Ok(pair) => pair,
            Err(e) => {
                rule.dispose();
                return (Err(e), tx);
            }
        };
        let match_limit = match limits.rlimit() {
            Some(limit) => match_rlimit(crate::compile::match_cost(&template), Some(limit)),
            None => None,
        };
        if match_limit.is_some() {
            warn_match_cost(&rule.tail);
        }
        rule.dispose();
        let runtime = match RuleRuntime::new_for_rule(
            owner,
            &template,
            precompile,
            MatchBudget::Fixed(match_limit),
            limits,
            world,
        ) {
            Ok(runtime) => runtime,
            Err(e) => return (Err(CompileError::Runtime(e)), tx),
        };
        proof_decl! { let tracked observations = Map::<(usize, u64), ObservedHistory>::tracked_empty(); }
        (
            Ok(Self {
                template,
                mode,
                store,
                runtime,
                #[cfg(verus_keep_ghost)]
                source: verus_exec_expr! { Ghost(source) },
                #[cfg(verus_keep_ghost)]
                snapshot: verus_exec_expr! { Ghost(tx@.after) },
                #[cfg(verus_keep_ghost)]
                transaction: tx,
                #[cfg(verus_keep_ghost)]
                observations: verus_exec_expr! { Tracked(observations) },
            }),
            tx,
        )
    }

    #[verus_spec(result => ensures result == self.mode_spec())]
    pub const fn mode(&self) -> RuleMode {
        proof! { reveal(CompiledRule::mode_spec); }
        self.mode
    }

    /// `None` is only a head mismatch; operational errors never become verdicts.
    /// Foreign native store owners yield `WrongHistoryOwner`; matching owners never do.
    /// Readiness excludes internal invariant failures on both matching and foreign-owner paths.
    #[verus_spec(result => requires decision_requires(*old(self), *history),
        ensures decision_result(*old(self), *final(self), *history, *candidate, result))]
    pub fn accepts_history(
        &mut self,
        history: &History,
        candidate: &Record,
    ) -> Result<Option<bool>, HistoryError> {
        let mut limits = self.store.limiter();
        self.accepts_history_with_limits(history, candidate, &mut limits, &mut ObservationWorld)
    }

    #[verus_spec(result => requires decision_requires(*old(self), *history),
        ensures decision_result(*old(self), *final(self), *history, *candidate, result))]
    pub(crate) fn accepts_history_with_limits<L: Limits>(
        &mut self,
        history: &History,
        candidate: &Record,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<Option<bool>, HistoryError> {
        if !Self::same_owner(&self.store, history.store()) {
            return Err(HistoryError::WrongHistoryOwner);
        }
        proof! { raw::lemma_history_wf(*history); }
        let owner = history_store::record::borrow_store(&self.store);
        let (encoded, _tx) = owner.encode_observed(
            candidate,
            limits,
            world,
            verus_exec_expr! { Ghost(compiled_snapshot(*self)) },
            verus_exec_expr! { Ghost(raw::history_snapshot(*history)) },
        );
        let request = match encoded {
            Ok(request) => request,
            Err(e) => {
                proof! { *self.transaction = _tx@; }
                return Err(e);
            }
        };
        let result = self.accepts_encoded_with_limits(
            history,
            candidate,
            &request,
            verus_exec_expr! { Ghost(_tx@.after) },
            limits,
            world,
        );
        proof! {
            *self.transaction = _tx@;
            assert(books::encode_result(_tx@, *candidate, Ok(request)));
        }
        result
    }

    /// Evaluate an already encoded candidate without reacquiring the shared registry.
    #[verus_spec(result => requires decision_requires(*old(self), *history), old(self).store == raw::store_of(*history),
        books::snapshot_wf(_snapshot@, old(self).store.capacity_spec()), books::snapshot_extends(compiled_snapshot(*old(self)), _snapshot@),
        books::snapshot_extends(raw::history_snapshot(*history), _snapshot@), books::record_encoded(_snapshot@, _candidate@, *request),
        encoding::event_representation(books::numeric_values(*request), request@),
        ensures compiled_structure_frame(*old(self), *final(self)), dsl_result(source_rule(*old(self)), *history, *_candidate, result),
            result matches Err(e) ==> dsl::resource_error(e) && compiled_cursor_frame(*old(self), *final(self)))]
    pub(crate) fn accepts_encoded_with_limits<L: Limits>(
        &mut self,
        history: &History,
        _candidate: &Record,
        request: &NumericEvent,
        _snapshot: Ghost<Snapshot>,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<Option<bool>, HistoryError> {
        proof_decl! { let ghost entry = *self; }
        proof! {
            raw::lemma_history_wf(*history);
            assert(history.id() == history.numeric().id());
            history_store::history::lemma_stored_history_view(*history.numeric());
            let ghost registry = books::registry_id(&self.store);
            lemma_history_compatible(registry, history.id(), *history.numeric(),
                self.runtime.snapshots@, self.observations.borrow(), history.registration_ref(), history.lifecycle_ref());
            let key = (history.id(), history.numeric().revision());
            let events = history_store::store::verify::events_view(raw::stored_events(history.numeric()));
            crate::runtime::verify::lemma_cursor_cache_observe(self.runtime.pair,
                self.runtime.cursors@, self.runtime.snapshots@, history.id(), history.numeric().revision(), events);
            let tracked observation = ObservedHistory {
                snapshot: history.lifecycle_ref().observe(),
                registration: history.registration_ref().duplicate(),
            };
            lemma_observations_insert(registry, self.runtime.snapshots@, self.observations@, key, events, observation);
            self.observations.borrow_mut().tracked_insert(key, observation);
            *self.runtime.snapshots = self.runtime.snapshots@.insert(key, events);
            assert(compiled_wf(*self));
        }
        proof_decl! { let ghost observed = self.runtime.snapshots@; }
        let first = self
            .runtime
            .accepts(&self.template, request, history.numeric(), limits, world);
        proof! {
            let key = (history.id(), history.numeric().revision());
            let events = history_store::store::verify::events_view(raw::stored_events(history.numeric()));
            assert(observed.insert(key, events) =~= observed);
            assert(self.runtime.snapshots@ == observed);
            assert(compiled_wf(*self));
        }
        let result = match first {
            Err(HistoryError::GraphBudget { .. } | HistoryError::GraphIndex) => {
                // A failed replacement must not discard the old committed cursor cache.
                let mut replacement = RuleRuntime::new_for_rule(
                    &self.store,
                    &self.template,
                    cfg!(feature = "cache"),
                    self.runtime.match_budget,
                    limits,
                    world,
                )?;
                #[cfg(feature = "bench-cursor-cache")]
                {
                    replacement.skip_cursor_cache = self.runtime.skip_cursor_cache;
                }
                proof_decl! { let tracked mut replacement_observations = Map::<(usize, u64), ObservedHistory>::tracked_empty(); }
                proof! {
                    history_store::history::lemma_stored_history_view(*history.numeric());
                    let tracked observation = ObservedHistory {
                        snapshot: history.lifecycle_ref().observe(),
                        registration: history.registration_ref().duplicate(),
                    };
                    let key = (history.id(), history.numeric().revision());
                    let events = history_store::store::verify::events_view(raw::stored_events(history.numeric()));
                    lemma_observations_insert(books::registry_id(&self.store), replacement.snapshots@,
                        replacement_observations, key, events, observation);
                    replacement_observations.tracked_insert(key, observation);
                    *replacement.snapshots = replacement.snapshots@.insert(key, events);
                    assert(decision::runtime_represents(self.template, replacement));
                }
                proof_decl! { let ghost new_snapshots = replacement.snapshots@; }
                let answer = replacement.accepts(
                    &self.template,
                    request,
                    history.numeric(),
                    limits,
                    world,
                )?;
                proof! {
                    let key = (history.id(), history.numeric().revision());
                    let events = history_store::store::verify::events_view(raw::stored_events(history.numeric()));
                    assert(new_snapshots.insert(key, events) =~= new_snapshots);
                    assert(replacement.snapshots@ == new_snapshots);
                    assert(observations_wf(books::registry_id(&self.store),
                        replacement.snapshots@, replacement_observations));
                }
                self.runtime = replacement;
                proof! {
                    *self.observations = replacement_observations;
                    assert(compiled_wf(*self));
                }
                Ok(answer)
            }
            other => other,
        };
        proof! { lemma_record_result(entry, *history, *_candidate, *request, _snapshot@, result); }
        result
    }
}

#[cfg(any(test, feature = "test-util"))]
impl CompiledRule {
    /// Construct the same runtime without optional precompilation for work probes.
    pub fn new_lazy(store: Arc<Store>, rule: Rule) -> Result<Self, CompileError> {
        let mut limits = store.limiter();
        Self::construct(
            store,
            rule,
            false,
            &mut limits,
            &mut ObservationWorld,
            verus_exec_expr! { Ghost(books::empty_snapshot(store.capacity_spec())) },
        )
        .0
    }

    pub fn work_counters(&self) -> &crate::runtime::WorkCounters {
        self.runtime.work_counters()
    }

    pub fn work_events(&self) -> usize {
        self.runtime.work_events()
    }

    pub fn reset_work_events(&mut self) {
        self.runtime.reset_work_events();
    }

    pub fn cursor_positions(
        &self,
    ) -> alloc::vec::Vec<(usize, junco_core::kernel::Bindings, u64, usize)> {
        self.runtime.cursor_positions()
    }

    pub fn replace_graph_byte_pressure(&mut self, bytes: usize) -> usize {
        self.runtime.replace_graph_byte_pressure(bytes)
    }

    pub fn set_answer_checkpoint_failure(&mut self, fail: bool) {
        self.runtime.set_answer_checkpoint_failure(fail);
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use history_syntax::Value;
    use history_syntax::syntax::{AtomPattern, Comparison, Head, Pattern, TestExpr};
    use junco_core::limits::{LimitError, Unmetered};

    #[test]
    fn match_meter_is_needed_only_below_the_cost() {
        assert_eq!(match_rlimit(6, None), None);
        assert_eq!(match_rlimit(6, Some(7)), None);
        assert_eq!(match_rlimit(6, Some(6)), None);
        assert_eq!(match_rlimit(6, Some(5)), Some(5));
        assert_eq!(match_rlimit(0, Some(0)), None);
    }

    fn probe(actor: i64, action: i64, resource: i64) -> Record {
        Record::new([
            ("actor", Value::int(actor)),
            ("action", Value::int(action)),
            ("resource", Value::int(resource)),
        ])
    }

    fn head() -> Head {
        Head::new([
            ("actor", Pattern::variable("actor")),
            ("action", Pattern::constant(2)),
            ("resource", Pattern::variable("resource")),
        ])
    }

    fn reads() -> Rule {
        Rule::new(
            RuleMode::Require,
            head(),
            RegexExpr::star(RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new("action", Pattern::constant(1)),
            ))),
        )
    }

    #[test]
    fn consuming_constructor_disposes_deep_success_and_unbound_failure() {
        let store = Arc::new(Store::new(3).unwrap());
        let mut valid = RegexExpr::epsilon();
        let mut invalid = RegexExpr::test(TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new("actor", Pattern::variable("missing")),
        ));
        for _ in 0..4096 {
            valid = RegexExpr::star(valid);
            invalid = RegexExpr::star(invalid);
        }
        let mut compiled = CompiledRule::new(
            Arc::clone(&store),
            Rule::new(RuleMode::Require, head(), valid),
        )
        .unwrap();
        let history = History::new(Arc::clone(&store)).unwrap();
        assert_eq!(
            compiled.accepts_history(&history, &probe(1, 2, 1)),
            Ok(Some(true))
        );
        assert!(matches!(CompiledRule::new(store,
            Rule::new(RuleMode::Require, head(), invalid)),
            Err(CompileError::UnboundVariable { name }) if name == "missing"));
    }

    struct FailPublication;
    impl Limits for FailPublication {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Err(LimitError::MemoryLimitExceeded { usage: 2, limit: 1 })
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
    }

    #[test]
    fn answer_and_publication_errors_preserve_committed_cursors_and_history() {
        let store = Arc::new(Store::new(3).unwrap());
        let mut history = History::from_events(Arc::clone(&store), [probe(1, 1, 1)]).unwrap();
        let mut compiled = CompiledRule::new_lazy(store, reads()).unwrap();
        let candidate = probe(1, 2, 1);
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Ok(Some(true))
        );
        let prior = compiled.cursor_positions();
        history.push(probe(1, 1, 1)).unwrap();
        let revision = history.numeric().revision();
        let raw = history.as_slice().to_vec();
        let numeric = history.numeric().as_slice().to_vec();

        compiled.set_answer_checkpoint_failure(true);
        assert!(matches!(
            compiled.accepts_history(&history, &candidate),
            Err(HistoryError::Limit(_))
        ));
        compiled.set_answer_checkpoint_failure(false);
        assert_eq!(compiled.cursor_positions(), prior);
        assert!(matches!(
            compiled.accepts_history_with_limits(
                &history,
                &candidate,
                &mut FailPublication,
                &mut ObservationWorld
            ),
            Err(HistoryError::Limit(_))
        ));
        assert_eq!(compiled.cursor_positions(), prior);
        assert_eq!(history.as_slice(), raw);
        assert_eq!(history.numeric().as_slice(), numeric);
        assert_eq!(history.numeric().revision(), revision);
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Ok(Some(true))
        );
    }

    #[test]
    fn failed_graph_replacement_keeps_old_generation_cache() {
        let store = Arc::new(Store::new(3).unwrap());
        let mut history = History::from_events(Arc::clone(&store), [probe(1, 1, 1)]).unwrap();
        let read = || {
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new("action", Pattern::constant(1)),
            ))
        };
        let rule = Rule::new(
            RuleMode::Require,
            head(),
            RegexExpr::concat([RegexExpr::star(read()), read()]),
        );
        let mut compiled = CompiledRule::new_lazy(store, rule).unwrap();
        let candidate = probe(1, 2, 1);
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Ok(Some(true))
        );
        let prior = compiled.cursor_positions();
        history.push(probe(1, 1, 1)).unwrap();
        let pressure =
            compiled.replace_graph_byte_pressure(junco_core::limits::MAX_GRAPH_BYTES + 1);
        let request = compiled
            .store
            .encode_record(&candidate, &mut Unmetered, &mut ObservationWorld)
            .unwrap();
        assert!(matches!(
            compiled.runtime.accepts(
                &compiled.template,
                &request,
                history.numeric(),
                &mut Unmetered,
                &mut ObservationWorld
            ),
            Err(HistoryError::GraphBudget { .. })
        ));
        assert!(matches!(
            compiled.accepts_history_with_limits(
                &history,
                &candidate,
                &mut FailPublication,
                &mut ObservationWorld
            ),
            Err(HistoryError::Limit(_))
        ));
        assert_eq!(compiled.cursor_positions(), prior);
        assert_eq!(
            compiled.replace_graph_byte_pressure(pressure),
            junco_core::limits::MAX_GRAPH_BYTES + 1
        );
        compiled.replace_graph_byte_pressure(junco_core::limits::MAX_GRAPH_BYTES + 1);
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Ok(Some(true))
        );
        assert_eq!(compiled.work_events(), 2);
        compiled.reset_work_events();
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Ok(Some(true))
        );
        assert_eq!(compiled.work_events(), 0);
    }

    #[test]
    fn candidate_allocation_failure_keeps_prior_cursors_and_history() {
        let store = Arc::new(Store::new(3).unwrap());
        let history = History::from_events(Arc::clone(&store), [probe(1, 1, 1)]).unwrap();
        let mut compiled = CompiledRule::new(store, reads()).unwrap();
        assert_eq!(
            compiled.accepts_history(&history, &probe(1, 2, 1)),
            Ok(Some(true))
        );
        let prior = compiled.cursor_positions();
        // The byte domains are shared across tests; this actor must require a fresh ID.
        let fresh = probe(i64::MIN + 52_319, 2, 1);
        let failure = junco_core::observation::fail_reservations_after(0);
        assert_eq!(
            compiled.accepts_history(&history, &fresh),
            Err(HistoryError::AllocationFailed)
        );
        drop(failure);
        assert_eq!(compiled.cursor_positions(), prior);
        assert_eq!(history.as_slice(), [probe(1, 1, 1)]);
        assert_eq!(history.numeric().len(), 1);
        assert_eq!(history.numeric().revision(), 0);
        assert_eq!(compiled.accepts_history(&history, &fresh), Ok(Some(true)));
    }

    #[test]
    fn foreign_owner_is_rejected_before_encoding_candidate() {
        let store = Arc::new(Store::new(4).unwrap());
        let history = History::new(Arc::new(Store::new(4).unwrap())).unwrap();
        let mut compiled = CompiledRule::new(Arc::clone(&store), reads()).unwrap();
        let fields = store.fields();
        let candidate = Record::new([("new", Value::int(1))]);
        assert_eq!(
            compiled.accepts_history(&history, &candidate),
            Err(HistoryError::WrongHistoryOwner)
        );
        assert_eq!(store.fields(), fields);
        assert!(compiled.cursor_positions().is_empty());
    }

    #[test]
    fn four_coordinate_decisions_bind_and_retain_the_whole_candidate() {
        let four = |p, h, a, l| {
            Record::new([
                ("principal", Value::int(p)),
                ("handle", Value::int(h)),
                ("action", Value::int(a)),
                ("label", Value::int(l)),
            ])
        };
        let variable = |field| {
            TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(field, Pattern::variable(field)),
            )
        };
        let rule = Rule::new(
            RuleMode::Require,
            Head::new([
                ("principal", Pattern::variable("principal")),
                ("handle", Pattern::variable("handle")),
                ("action", Pattern::constant(3)),
                ("label", Pattern::variable("label")),
            ]),
            RegexExpr::star(RegexExpr::test(TestExpr::and([
                variable("principal"),
                variable("handle"),
                TestExpr::atom(
                    Comparison::Eq,
                    AtomPattern::new("action", Pattern::constant(1)),
                ),
                variable("label"),
            ]))),
        );
        let store = Arc::new(Store::new(4).unwrap());
        let mut history =
            History::from_events(Arc::clone(&store), [four(7, 11, 1, 9), four(7, 11, 1, 9)])
                .unwrap();
        let mut compiled = CompiledRule::new(store, rule).unwrap();
        let matching = four(7, 11, 3, 9);
        assert_eq!(
            compiled.accepts_history(&history, &matching),
            Ok(Some(true))
        );
        for different in [four(8, 11, 3, 9), four(7, 12, 3, 9), four(7, 11, 3, 8)] {
            assert_eq!(
                compiled.accepts_history(&history, &different),
                Ok(Some(false))
            );
        }
        assert_eq!(
            compiled.accepts_history(&history, &four(7, 11, 4, 9)),
            Ok(None)
        );
        history.push(four(7, 11, 1, 8)).unwrap();
        assert_eq!(
            compiled.accepts_history(&history, &matching),
            Ok(Some(false))
        );
        history.truncate(2).unwrap();
        assert_eq!(
            compiled.accepts_history(&history, &matching),
            Ok(Some(true))
        );
    }
}

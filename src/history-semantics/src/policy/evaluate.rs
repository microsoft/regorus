//! Checked ordered construction and first-violation selection for trace-policy tables.
//! Native leaves unpack source/callback fields and invoke only the selected diagnostic.

use alloc::{sync::Arc, vec::Vec};

#[cfg(verus_keep_ghost)]
use self::verify::*;
use super::decision::PolicyDecision;
#[cfg(verus_keep_ghost)]
use super::rule::verify::{diagnostic_output, policy_rule_diagnostic, policy_rule_source};
use super::rule::{NativeDiagnostic, PolicyRule};
use crate::CompiledRule;
#[cfg(verus_keep_ghost)]
use crate::compiled_rule::verify as compiled;
#[cfg(verus_keep_ghost)]
use history_store::record::verify as books;
use history_store::{History, Store};
use history_syntax::{Record, Rule, RuleMode};
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
#[cfg(verus_keep_ghost)]
use junco_core::spec::semantics as sem;
#[cfg(verus_keep_ghost)]
use junco_core::verify::history_specs::{no_invariant_compile_failure, no_invariant_failure};
use junco_core::{CompileError, HistoryError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::view::DeepView;

#[cfg(verus_keep_ghost)]
verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};
}

#[cfg(verus_keep_ghost)]
use history_store::history::verify as raw;
#[cfg(verus_keep_ghost)]
use history_store::store::Event as NumericEvent;

#[cfg(not(verus_keep_ghost))]
type DiagnosticTrace = ();

#[cfg(verus_keep_ghost)]
vstd::prelude::verus! {
pub(crate) struct DiagnosticCall {
    pub index: nat,
    pub source: history_syntax::Rule,
    pub diagnostic_id: int,
    pub failed_precondition: Seq<char>,
    pub allowed_fixes: Seq<Seq<char>>,
}

pub(crate) tracked struct DiagnosticTrace {
    pub ghost context_calls: nat,
    pub ghost diagnostic_calls: nat,
    pub ghost calls: Seq<DiagnosticCall>,
}

impl DiagnosticTrace {
    pub(crate) open spec fn wf(self) -> bool {
        self.context_calls == self.calls.len() && self.diagnostic_calls == self.calls.len()
    }
    pub(crate) proof fn empty() -> (tracked trace: Self)
        ensures trace.wf(), trace.calls == Seq::<DiagnosticCall>::empty(),
    {
        DiagnosticTrace { context_calls: 0, diagnostic_calls: 0, calls: Seq::empty() }
    }
}
}

#[verus_verify]
#[verus_verify(external_body)]
#[verus_spec(result => requires mut_ref_current(_trace@).wf(), _diagnostic_id@ == diagnostic.id(),
    call_requires(context, ()),
    ensures result is Deny, mut_ref_future(_trace@).wf(),
        mut_ref_future(_trace@).context_calls == mut_ref_current(_trace@).context_calls + 1,
        mut_ref_future(_trace@).diagnostic_calls == mut_ref_current(_trace@).diagnostic_calls + 1,
        result matches PolicyDecision::Deny { failed_precondition, allowed_fixes } ==>
            mut_ref_future(_trace@).calls == mut_ref_current(_trace@).calls.push(DiagnosticCall {
                index: _index@, source: _source@, diagnostic_id: _diagnostic_id@,
                failed_precondition: failed_precondition@, allowed_fixes: allowed_fixes.deep_view(),
            }) && exists|value: &C| call_ensures(context, (), value)
                && diagnostic_output(_diagnostic_id@, *value, failed_precondition@, allowed_fixes.deep_view()))]
fn render_denial<'a, C: 'a, F: FnOnce() -> &'a C>(
    diagnostic: &super::rule::NativeDiagnostic<C>,
    context: F,
    _index: vstd::prelude::Ghost<vstd::prelude::nat>,
    _source: vstd::prelude::Ghost<history_syntax::Rule>,
    _diagnostic_id: vstd::prelude::Ghost<vstd::prelude::int>,
    _trace: vstd::prelude::Tracked<&mut DiagnosticTrace>,
) -> PolicyDecision {
    let (failed_precondition, allowed_fixes) = (diagnostic.inner)(context());
    PolicyDecision::Deny {
        failed_precondition,
        allowed_fixes,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open(crate) spec fn policy_decision_result<C>(before: CompiledPolicy<C>, after: CompiledPolicy<C>,
    history: History, candidate: Record, result: Result<PolicyDecision, HistoryError>) -> bool {
    verify::policy_wf(after) && verify::policy_frame(before, after)
        && no_invariant_failure(result)
        && verify::policy_input_result(after, history, candidate, result)
        && ((result == Err(HistoryError::WrongHistoryOwner))
            == !books::same_store_owner(before.store, history_store::history::verify::store_of(history)))
        && match result {
            Err(_) => after.callback_trace@ == before.callback_trace@,
            Ok(PolicyDecision::Grant) => after.callback_trace@ == before.callback_trace@
                && crate::compiled_rule::verify::ordered_result(verify::policy_sources(before), history, candidate, Ok(None)),
            Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) => {
                let call = after.callback_trace@.calls.last();
                let index = call.index as int;
                after.callback_trace@.calls.len() == before.callback_trace@.calls.len() + 1
                    && 0 <= index < verify::policy_sources(before).len()
                    && (sem::least_violation(sem::rule_views(verify::policy_sources(before)), candidate,
                            history_store::history::verify::raw_events(history), index))
                    && after.callback_trace@.calls == before.callback_trace@.calls.push(DiagnosticCall {
                        index: call.index, source: verify::policy_sources(before)[index],
                        diagnostic_id: verify::policy_diagnostic_ids(before)[index],
                        failed_precondition: failed_precondition@, allowed_fixes: allowed_fixes.deep_view(),
                    })
            },
        }
}

// The value here is the actual context returned at the selected callback invocation.
// Outputs are observations, never a deterministic function of a callback identity.
pub open(crate) spec fn policy_context_result<C, F: FnOnce() -> C>(
    after: CompiledPolicy<C>, context: F, result: Result<PolicyDecision, HistoryError>,
) -> bool {
    result matches Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) ==>
        exists|value: C| call_ensures(context, (), value)
            && diagnostic_output(after.callback_trace@.calls.last().diagnostic_id,
                value, failed_precondition@, allowed_fixes.deep_view())
}
}

/// One compiled runtime rule paired with the diagnostic rendered when it is violated.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(C))]
pub(crate) struct CompiledPolicyRule<C> {
    pub(crate) runtime: CompiledRule,
    pub(crate) diagnostic: NativeDiagnostic<C>,
}

/// A policy table whose compiled rules and caches survive successive decisions.
///
/// Construction checks source order and physical diagnostic pairing. Native field projection
/// and arbitrary diagnostic invocation remain explicit leaves, not callback content laws.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(C))]
pub struct CompiledPolicy<C> {
    pub(crate) store: Arc<Store>,
    pub(crate) rules: Vec<CompiledPolicyRule<C>>,
    #[cfg(verus_keep_ghost)]
    pub(crate) compilation: Ghost<books::Snapshot>,
    #[cfg(verus_keep_ghost)]
    pub(crate) input: Ghost<Option<books::Transaction>>,
    #[cfg(verus_keep_ghost)]
    pub(crate) callback_trace: Tracked<DiagnosticTrace>,
}

// Move the two native fields together; this leaf asserts no constructor or iterator law.
#[verus_verify]
#[verus_verify(external_body)]
#[verus_spec(result => ensures result.0 == policy_rule_source(item),
    result.1.id() == policy_rule_diagnostic(item))]
fn unpack_policy_rule<C>(item: PolicyRule<C>) -> (Rule, NativeDiagnostic<C>) {
    let PolicyRule { rule, diagnostic } = item;
    #[cfg(verus_keep_ghost)]
    {
        (rule, diagnostic)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        (rule, NativeDiagnostic { inner: diagnostic })
    }
}

#[cfg(verus_keep_ghost)]
pub mod verify {
    use super::*;
    verus! {
    broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

    pub open(crate) spec fn entry_sources<C>(entries: Seq<CompiledPolicyRule<C>>) -> Seq<Rule> {
        entries.map(|i: int, entry: CompiledPolicyRule<C>| compiled::source_rule(entry.runtime))
    }
    pub open(crate) spec fn entry_diagnostic_ids<C>(entries: Seq<CompiledPolicyRule<C>>) -> Seq<int> {
        entries.map(|i: int, entry: CompiledPolicyRule<C>| entry.diagnostic.id())
    }
    pub open(crate) spec fn policy_entries_wf<C>(entries: Seq<CompiledPolicyRule<C>>, store: Arc<Store>) -> bool {
        books::store_wf(*store) && forall|i: int| 0 <= i < entries.len() ==>
            compiled::compiled_wf(entries[i].runtime) && entries[i].runtime.store == store
    }
    pub(crate) open spec fn entries_at<C>(entries: Seq<CompiledPolicyRule<C>>, snapshot: books::Snapshot) -> bool {
        forall|i: int| 0 <= i < entries.len() ==>
            books::snapshot_extends(compiled::compiled_snapshot(#[trigger] entries[i].runtime), snapshot)
    }

    pub open(crate) spec fn policy_input<C>(policy: CompiledPolicy<C>) -> Option<books::Transaction> {
        policy.input@
    }

    /// Foreign histories never acquire the registry. Otherwise the receipt records this call's acquisition.
    pub open(crate) spec fn policy_input_result<C, T>(policy: CompiledPolicy<C>, history: History,
        candidate: Record, result: Result<T, HistoryError>) -> bool {
        if result == Err(HistoryError::WrongHistoryOwner) { policy.input@ is None }
        else {
            let tx = policy.input@.unwrap();
            policy.input@ is Some && books::transaction_frame(&*policy.store, policy.compilation@, raw::history_snapshot(history), tx)
                && match result {
                    Err(e) if !sem::resource_error(e) => books::encode_result(tx, candidate, Err(e)),
                    Err(e) => books::encode_result(tx, candidate, Err(e))
                        || exists|n: NumericEvent| #[trigger] books::encode_result(tx, candidate, Ok(n)),
                    Ok(_) => exists|n: NumericEvent| #[trigger] books::encode_result(tx, candidate, Ok(n)),
                }
        }
    }
    pub open(crate) spec fn policy_entries_frame<C>(before: Seq<CompiledPolicyRule<C>>, after: Seq<CompiledPolicyRule<C>>) -> bool {
        before.len() == after.len() && entry_diagnostic_ids(before) == entry_diagnostic_ids(after)
            && forall|i: int| 0 <= i < before.len() ==>
                compiled::compiled_structure_frame(before[i].runtime, after[i].runtime)
    }
    pub(crate) proof fn lemma_policy_entries_frame_facts<C>(
        before: Seq<CompiledPolicyRule<C>>, after: Seq<CompiledPolicyRule<C>>)
        requires policy_entries_frame(before, after),
        ensures entry_sources(before) == entry_sources(after),
            entry_diagnostic_ids(before) == entry_diagnostic_ids(after),
    {
        assert(entry_sources(before) =~= entry_sources(after));
    }
    pub open(crate) spec fn policy_store<C>(policy: CompiledPolicy<C>) -> Arc<Store> { policy.store }
    pub open(crate) spec fn policy_trace<C>(policy: CompiledPolicy<C>) -> DiagnosticTrace { policy.callback_trace@ }
    pub open(crate) spec fn policy_trace_empty<C>(policy: CompiledPolicy<C>) -> bool {
        policy.callback_trace@.calls == Seq::<DiagnosticCall>::empty()
    }
    pub open(crate) spec fn policy_sources<C>(policy: CompiledPolicy<C>) -> Seq<Rule> {
        entry_sources(policy.rules@)
    }
    pub open(crate) spec fn policy_diagnostic_ids<C>(policy: CompiledPolicy<C>) -> Seq<int> {
        entry_diagnostic_ids(policy.rules@)
    }
    pub open(crate) spec fn policy_wf<C>(policy: CompiledPolicy<C>) -> bool {
        policy_entries_wf(policy.rules@, policy.store) && policy.callback_trace@.wf()
            && books::snapshot_published(books::registry_id(&*policy.store), policy.compilation@)
            && entries_at(policy.rules@, policy.compilation@)
    }
    pub open(crate) spec fn policy_frame<C>(before: CompiledPolicy<C>, after: CompiledPolicy<C>) -> bool {
        policy_wf(after) && before.store == after.store && policy_entries_frame(before.rules@, after.rules@)
            && before.compilation@ == after.compilation@
    }

    /// Callback observations expose selection and cardinality, not the native log representation.
    pub open(crate) spec fn policy_context_calls<C>(policy: CompiledPolicy<C>) -> nat {
        policy.callback_trace@.context_calls
    }
    pub open(crate) spec fn policy_diagnostic_calls<C>(policy: CompiledPolicy<C>) -> nat {
        policy.callback_trace@.diagnostic_calls
    }
    pub open(crate) spec fn policy_selected_index<C>(policy: CompiledPolicy<C>) -> nat {
        policy.callback_trace@.calls.last().index
    }
    pub open(crate) spec fn policy_selected_source<C>(policy: CompiledPolicy<C>) -> Rule {
        policy.callback_trace@.calls.last().source
    }
    pub open(crate) spec fn policy_selected_diagnostic_id<C>(policy: CompiledPolicy<C>) -> int {
        policy.callback_trace@.calls.last().diagnostic_id
    }
    pub open(crate) spec fn policy_callbacks_frame<C>(before: CompiledPolicy<C>, after: CompiledPolicy<C>) -> bool {
        after.callback_trace@ == before.callback_trace@
    }

    /// Constructor and retained-state facts needed by public decision clients.
    pub proof fn lemma_policy_wf<C>(policy: CompiledPolicy<C>)
        requires policy_wf(policy),
        ensures books::store_wf(*policy_store(policy)),
            policy_sources(policy).len() == policy_diagnostic_ids(policy).len(),
            policy_context_calls(policy) == policy_diagnostic_calls(policy),
            policy_trace_empty(policy) ==> policy_context_calls(policy) == 0 && policy_diagnostic_calls(policy) == 0,
    {}

    /// Eliminates ordered decisions while keeping compiled entries and callback logs private.
    pub proof fn lemma_policy_decision_result_facts<C>(
        before: CompiledPolicy<C>, after: CompiledPolicy<C>,
        history: History, candidate: Record, result: Result<PolicyDecision, HistoryError>)
        requires policy_decision_result(before, after, history, candidate, result),
        ensures policy_wf(after), policy_frame(before, after),
            policy_store(after) == policy_store(before),
            policy_sources(after) == policy_sources(before),
            policy_diagnostic_ids(after) == policy_diagnostic_ids(before),
            no_invariant_failure(result),
            policy_input_result(after, history, candidate, result),
            (result == Err(HistoryError::WrongHistoryOwner))
                == !books::same_store_owner(policy_store(before), history_store::history::verify::store_of(history)),
            match result {
                Err(_) => policy_callbacks_frame(before, after)
                    && policy_context_calls(after) == policy_context_calls(before)
                    && policy_diagnostic_calls(after) == policy_diagnostic_calls(before),
                Ok(PolicyDecision::Grant) => policy_callbacks_frame(before, after)
                    && policy_context_calls(after) == policy_context_calls(before)
                    && policy_diagnostic_calls(after) == policy_diagnostic_calls(before)
                    && compiled::ordered_result(policy_sources(before), history, candidate, Ok(None))
                    && (sem::policy_permits(
                        sem::rule_views(policy_sources(before)), candidate, history_store::history::verify::raw_events(history))),
                Ok(PolicyDecision::Deny { .. }) => policy_selected_index(after) < policy_sources(before).len()
                    && policy_selected_source(after) == policy_sources(before)[policy_selected_index(after) as int]
                    && policy_selected_diagnostic_id(after) == policy_diagnostic_ids(before)[policy_selected_index(after) as int]
                    && (sem::least_violation(sem::rule_views(policy_sources(before)),
                        candidate, history_store::history::verify::raw_events(history), policy_selected_index(after) as int))
                    && (policy_wf(before) ==> policy_context_calls(after) == policy_context_calls(before) + 1
                        && policy_diagnostic_calls(after) == policy_diagnostic_calls(before) + 1),
            },
    {
        lemma_policy_entries_frame_facts(before.rules@, after.rules@);
        if let Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) = result {
            let call = after.callback_trace@.calls.last();
            let appended = DiagnosticCall {
                index: call.index, source: policy_sources(before)[call.index as int],
                diagnostic_id: policy_diagnostic_ids(before)[call.index as int],
                failed_precondition: failed_precondition@, allowed_fixes: allowed_fixes.deep_view(),
            };
            assert(after.callback_trace@.calls == before.callback_trace@.calls.push(appended));
            assert(call == appended);
        }
    }

    /// Retains the actual context/output observation separately from the five-argument result API.
    pub proof fn lemma_policy_context_result_facts<C, F: FnOnce() -> C>(
        after: CompiledPolicy<C>, context: F, result: Result<PolicyDecision, HistoryError>)
        requires policy_context_result(after, context, result),
        ensures result matches Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) ==>
            exists|value: C| call_ensures(context, (), value)
                && diagnostic_output(policy_selected_diagnostic_id(after), value,
                    failed_precondition@, allowed_fixes.deep_view()),
    {
        reveal(policy_context_result);
        reveal(policy_selected_diagnostic_id);
        if let Ok(PolicyDecision::Deny { .. }) = result {
            assert(policy_selected_diagnostic_id(after) == after.callback_trace@.calls.last().diagnostic_id);
        }
    }
    // Iterator identity conversion lets the map caller observe actual constructor completion.
    pub(crate) proof fn lemma_completed_iterator_conversion<I: Iterator>(iterator: I)
        requires iterator.obeys_prophetic_iter_laws(),
            exists|actual: I| call_ensures(I::into_iter, (iterator,), actual)
                && (actual.obeys_prophetic_iter_laws() ==> actual.will_return_none()),
        ensures iterator.will_return_none(),
    {
        let actual = choose|actual: I| call_ensures(I::into_iter, (iterator,), actual)
            && (actual.obeys_prophetic_iter_laws() ==> actual.will_return_none());
        assert(actual == iterator);
    }
    }
}

#[verus_verify]
impl<C> CompiledPolicy<C> {
    /// Keeps arbitrary conversions streaming; exact input facts require their conversion law.
    #[verus_spec(result => requires books::store_wf(*store),
        ensures no_invariant_compile_failure(result),
            result matches Ok(policy) ==> policy_wf(policy) && policy_store(policy) == store
            && policy_trace_empty(policy)
            && forall|items: Seq<PolicyRule<C>>|
                junco_core::verify::history_specs::into_iter_yields(rules, items) ==>
                    policy_sources(policy) == items.map(|i: int, item: PolicyRule<C>| policy_rule_source(item))
                    && policy_diagnostic_ids(policy) == items.map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item)),
            result is Ok ==> exists|converted: I::IntoIter|
                call_ensures(I::into_iter, (rules,), converted)
                    && (converted.obeys_prophetic_iter_laws() ==> converted.will_return_none()))]
    pub fn from_rules<I: IntoIterator<Item = PolicyRule<C>>>(
        store: Arc<Store>,
        rules: I,
    ) -> Result<Self, CompileError> {
        proof_decl! { let ghost input = rules; }
        let convert = I::into_iter;
        let iterator = convert(rules);
        proof_decl! { let ghost converted = iterator; }
        proof! { assert(call_ensures(convert, (input,), converted)); }
        let result = Self::from_iterator(store, iterator);
        proof! {
            if let Ok(ref policy) = result {
                assert(exists|actual: I::IntoIter| call_ensures(I::into_iter, (input,), actual)
                    && (actual.obeys_prophetic_iter_laws() ==> actual.will_return_none()));
                assert forall|items: Seq<PolicyRule<C>>|
                    junco_core::verify::history_specs::into_iter_yields(input, items) implies
                        policy_sources(*policy) == items.map(|i: int, item: PolicyRule<C>| policy_rule_source(item))
                        && policy_diagnostic_ids(*policy) == items.map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item)) by {
                    assert(converted.obeys_prophetic_iter_laws());
                    assert(converted.remaining() == items);
                }
            }
        }
        result
    }
}

#[verus_verify]
impl<C> CompiledPolicy<C> {
    /// Compiles every source rule in order and preserves its paired diagnostic.
    #[verus_verify]
    #[verus_spec(result => requires books::store_wf(*store),
        ensures no_invariant_compile_failure(result),
            result matches Ok(policy) ==> policy_wf(policy) && policy_store(policy) == store
            && policy_sources(policy) == rules@.map(|i: int, item: PolicyRule<C>| policy_rule_source(item))
            && policy_diagnostic_ids(policy) == rules@.map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item))
            && policy_trace_empty(policy))]
    pub fn new(store: Arc<Store>, rules: Vec<PolicyRule<C>>) -> Result<Self, CompileError> {
        Self::from_iterator(store, rules.into_iter())
    }

    // Arbitrary iterators may diverge; actual yields are paired even without prophetic laws.
    #[verus_verify]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(result => requires books::store_wf(*store),
        ensures no_invariant_compile_failure(result),
            result matches Ok(policy) ==> policy_wf(policy) && policy.store == store
            && policy.callback_trace@.calls == Seq::<DiagnosticCall>::empty()
            && (iterator.obeys_prophetic_iter_laws() ==>
                policy_sources(policy) == iterator.remaining().map(|i: int, item: PolicyRule<C>| policy_rule_source(item))
                && policy_diagnostic_ids(policy) == iterator.remaining().map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item))
                && iterator.will_return_none()))]
    fn from_iterator<I: Iterator<Item = PolicyRule<C>>>(
        store: Arc<Store>,
        iterator: I,
    ) -> Result<Self, CompileError> {
        proof_decl! { let ghost original_iterator = iterator; }
        proof_decl! { let ghost mut yielded: Seq<PolicyRule<C>> = Seq::empty(); }
        proof_decl! { let ghost mut compilation = books::empty_snapshot(store.capacity_spec()); }
        proof! { books::lemma_empty_snapshot(&*store); }
        let mut compiled = Vec::new();
        let mut remaining = iterator;
        let mut limits = store.limiter();
        let mut world = ObservationWorld;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            books::store_wf(*store), policy_entries_wf(compiled@, store),
            books::snapshot_published(books::registry_id(&*store), compilation), entries_at(compiled@, compilation),
            compiled@.len() == yielded.len(),
            entry_sources(compiled@) == yielded.map(|i: int, item: PolicyRule<C>| policy_rule_source(item)),
            entry_diagnostic_ids(compiled@) == yielded.map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item)),
            original_iterator == iterator,
            remaining.obeys_prophetic_iter_laws() == original_iterator.obeys_prophetic_iter_laws(),
            remaining.obeys_prophetic_iter_laws() ==> remaining.will_return_none() == original_iterator.will_return_none(),
            remaining.obeys_prophetic_iter_laws() ==> yielded + remaining.remaining() == original_iterator.remaining()))]
        loop {
            let item = match remaining.next() {
                Some(item) => item,
                None => {
                    proof! {
                        if original_iterator.obeys_prophetic_iter_laws() {
                            assert(remaining.remaining().len() == 0);
                            assert(yielded =~= original_iterator.remaining());
                            assert(original_iterator.will_return_none());
                        }
                    }
                    return Ok(Self {
                        store,
                        rules: compiled,
                        #[cfg(verus_keep_ghost)]
                        compilation: verus_exec_expr! { Ghost(compilation) },
                        #[cfg(verus_keep_ghost)]
                        input: verus_exec_expr! { Ghost(None) },
                        #[cfg(verus_keep_ghost)]
                        callback_trace: verus_exec_expr! { Tracked(DiagnosticTrace::empty()) },
                    });
                }
            };
            proof_decl! { let ghost current_item = item; }
            proof_decl! { let ghost previous_entries = compiled@; }
            proof_decl! { let ghost previous_yielded = yielded; }
            let (rule, diagnostic) = unpack_policy_rule(item);
            if world.try_reserve_vec(&mut compiled, 1).is_err() {
                rule.dispose();
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant books::store_wf(*store)))]
                loop {
                    match remaining.next() {
                        Some(pending) => {
                            let (source, _diagnostic) = unpack_policy_rule(pending);
                            source.dispose();
                        }
                        None => return Err(CompileError::Runtime(HistoryError::AllocationFailed)),
                    }
                }
            }
            let (result, _tx) = CompiledRule::new_observed(
                history_store::record::share_store(&store),
                rule,
                &mut limits,
                &mut world,
                verus_exec_expr! { Ghost(compilation) },
            );
            let runtime = match result {
                Ok(runtime) => runtime,
                Err(error) =>
                {
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant books::store_wf(*store),
                         no_invariant_compile_failure::<CompiledRule>(Err(error))))]
                    loop {
                        match remaining.next() {
                            Some(pending) => {
                                let (source, _diagnostic) = unpack_policy_rule(pending);
                                source.dispose();
                            }
                            None => return Err(error),
                        }
                    }
                }
            };
            compiled.push(CompiledPolicyRule {
                runtime,
                diagnostic,
            });
            proof! {
                yielded = yielded.push(current_item);
                assert forall|i: int| 0 <= i < compiled@.len() implies
                    books::snapshot_extends(compiled::compiled_snapshot(#[trigger] compiled@[i].runtime), _tx@.after) by {
                    if i < previous_entries.len() {
                        assert(compiled@[i] == previous_entries[i]);
                        books::lemma_snapshot_extends_transitive(compiled::compiled_snapshot(previous_entries[i].runtime), compilation, _tx@.after);
                    }
                }
                compilation = _tx@.after;
                assert forall|i: int| 0 <= i < compiled@.len() implies
                    compiled::compiled_wf(compiled@[i].runtime) && compiled@[i].runtime.store == store by {
                    if i < previous_entries.len() {
                        assert(compiled@[i] == previous_entries[i]);
                    }
                }
                assert forall|i: int| 0 <= i < yielded.len() implies
                    compiled::source_rule(compiled@[i].runtime) == policy_rule_source(yielded[i])
                        && compiled@[i].diagnostic.id() == policy_rule_diagnostic(yielded[i]) by {
                    if i < previous_yielded.len() {
                        assert(compiled@[i] == previous_entries[i]);
                        assert(yielded[i] == previous_yielded[i]);
                        assert(entry_sources(previous_entries)[i] == previous_yielded.map(|j: int, item: PolicyRule<C>| policy_rule_source(item))[i]);
                        assert(entry_diagnostic_ids(previous_entries)[i] == previous_yielded.map(|j: int, item: PolicyRule<C>| policy_rule_diagnostic(item))[i]);
                    } else { assert(yielded[i] == current_item); }
                }
                assert(entry_sources(compiled@) =~= yielded.map(|i: int, item: PolicyRule<C>| policy_rule_source(item)));
                assert(entry_diagnostic_ids(compiled@) =~= yielded.map(|i: int, item: PolicyRule<C>| policy_rule_diagnostic(item)));
            }
        }
    }

    /// Returns the first violation without appending to the caller's history.
    ///
    /// `context` and the selected diagnostic run once on denial only. Foreign histories are
    /// rejected even by an empty table, before callbacks or candidate encoding.
    /// Matching native store owners cannot return `WrongHistoryOwner`.
    /// Operational errors cannot be internal invariant failures.
    #[verus_verify]
    #[verus_spec(result => requires verify::policy_wf(*old(self)), history_store::history::verify::history_wf(*history),
        call_requires(context, ()),
        ensures policy_decision_result(*old(self), *final(self), *history, *probe, result),
            policy_context_result(*final(self), context, result),
            no_invariant_failure(result))]
    pub fn decide(
        &mut self,
        history: &History,
        probe: &Record,
        context: impl FnOnce() -> C,
    ) -> Result<PolicyDecision, HistoryError> {
        let mut limits = history.store().limiter();
        self.decide_with_limits(history, probe, context, &mut limits, &mut ObservationWorld)
    }

    #[verus_verify]
    #[verus_spec(result => requires verify::policy_wf(*old(self)), history_store::history::verify::history_wf(*history),
        call_requires(context, ()),
        ensures policy_decision_result(*old(self), *final(self), *history, *probe, result),
            policy_context_result(*final(self), context, result),
            no_invariant_failure(result))]
    pub(super) fn decide_with_limits<L: Limits>(
        &mut self,
        history: &History,
        probe: &Record,
        context: impl FnOnce() -> C,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<PolicyDecision, HistoryError> {
        proof_decl! { let ghost entry = *self; }
        let index = self.first_violation_with(history, probe, limits, world)?;
        match index {
            None => Ok(PolicyDecision::Grant),
            Some(index) => {
                let value = context();
                Ok(self.render_selected(
                    index,
                    &value,
                    verus_exec_expr! { Ghost((entry, *history, *probe)) },
                ))
            }
        }
    }

    #[verus_verify]
    #[verus_spec(result => requires ({ let (entry, history, probe) = _scan@;
        policy_frame(entry, *old(self)) && old(self).callback_trace@ == entry.callback_trace@
            && index < old(self).rules@.len()
            && books::same_store_owner(entry.store, raw::store_of(history))
            && policy_input_result(*old(self), history, probe, Ok(Some(index)))
            && compiled::ordered_result(policy_sources(entry), history, probe, Ok(Some(index))) }),
        ensures policy_decision_result(_scan@.0, *final(self), _scan@.1, _scan@.2, Ok(result)),
            result matches PolicyDecision::Deny { failed_precondition, allowed_fixes } &&
                diagnostic_output(final(self).callback_trace@.calls.last().diagnostic_id, *context,
                    failed_precondition@, allowed_fixes.deep_view()))]
    pub(super) fn render_selected(
        &mut self,
        index: usize,
        context: &C,
        _scan: Ghost<(Self, History, Record)>,
    ) -> PolicyDecision {
        proof! { lemma_policy_entries_frame_facts(_scan@.0.rules@, self.rules@); }
        let rule = &self.rules[index];
        let argument = verus_exec_expr! { || -> (value: &C) ensures value == context { context } };
        let decision = render_denial(
            &rule.diagnostic,
            argument,
            verus_exec_expr! { Ghost(index as nat) },
            verus_exec_expr! { Ghost(compiled::source_rule(rule.runtime)) },
            verus_exec_expr! { Ghost(rule.diagnostic.id()) },
            verus_exec_expr! { Tracked(self.callback_trace.borrow_mut()) },
        );
        proof! { assert(self.callback_trace@.calls.last().diagnostic_id == rule.diagnostic.id()); }
        decision
    }

    #[verus_verify]
    #[verus_spec(result => requires verify::policy_wf(*old(self)), history_store::history::verify::history_wf(*history),
        ensures no_invariant_failure(result),
            verify::policy_wf(*final(self)), verify::policy_frame(*old(self), *final(self)),
            final(self).callback_trace@ == old(self).callback_trace@,
            policy_input_result(*final(self), *history, *probe, result),
            (result == Err(HistoryError::WrongHistoryOwner))
                == !books::same_store_owner(old(self).store, history_store::history::verify::store_of(*history)),
            result matches Ok(Some(index)) ==> index < final(self).rules@.len(),
            crate::compiled_rule::verify::ordered_result(verify::policy_sources(*old(self)), *history, *probe, result))]
    pub(super) fn first_violation_with<L: Limits>(
        &mut self,
        history: &History,
        probe: &Record,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<Option<usize>, HistoryError> {
        proof_decl! { let ghost entry = *self; }
        if !CompiledRule::same_owner(&self.store, history.store()) {
            proof! { self.input = Ghost(None); }
            return Err(HistoryError::WrongHistoryOwner);
        }
        proof! { raw::lemma_history_wf(*history); }
        let (encoded, _tx) = history_store::record::borrow_store(&self.store).encode_observed(
            probe,
            limits,
            world,
            verus_exec_expr! { Ghost(self.compilation@) },
            verus_exec_expr! { Ghost(raw::history_snapshot(*history)) },
        );
        proof! { self.input = Ghost(Some(_tx@)); }
        let encoded = encoded?;
        proof! { assert(exists|n: NumericEvent| #[trigger] books::encode_result(_tx@, *probe, Ok(n))); }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            index <= self.rules@.len(), verify::policy_wf(*self), verify::policy_frame(entry, *self),
            entry == *old(self),
            self.callback_trace@ == entry.callback_trace@,
            history_store::history::verify::history_wf(*history),
            books::same_store_owner(entry.store, history_store::history::verify::store_of(*history)),
            entry.store == raw::store_of(*history), self.input@ == Some(_tx@),
            books::transaction_frame(&*entry.store, entry.compilation@, raw::history_snapshot(*history), _tx@),
            books::encode_result(_tx@, *probe, Ok(encoded)),
            exists|n: NumericEvent| #[trigger] books::encode_result(_tx@, *probe, Ok(n)),
            forall|j: int| 0 <= j < index ==> !sem::rule_violated(
                verify::policy_sources(entry)[j]@, *probe, raw::raw_events(*history)),
            decreases self.rules@.len() - index))]
        while index < self.rules.len() {
            proof_decl! { let ghost before = *self; }
            let rule = &mut self.rules[index];
            proof! {
                assert(rule.runtime == before.rules@[index as int].runtime);
                books::lemma_snapshot_extends_transitive(compiled::compiled_snapshot(rule.runtime), before.compilation@, _tx@.after);
            }
            let answer = rule.runtime.accepts_encoded_with_limits(
                history,
                probe,
                &encoded,
                verus_exec_expr! { Ghost(_tx@.after) },
                limits,
                world,
            );
            let mode = rule.runtime.mode();
            proof! {
                compiled::lemma_dsl_violation(rule.runtime, *history, *probe, answer, mode);
                verify::lemma_policy_entries_frame_facts(entry.rules@, before.rules@);
                assert forall|j: int| 0 <= j < entry.rules@.len() implies
                    compiled::compiled_structure_frame(entry.rules@[j].runtime, self.rules@[j].runtime)
                        && self.rules@[j].diagnostic.id() == entry.rules@[j].diagnostic.id() by {
                    if j != index as int { assert(self.rules@[j] == before.rules@[j]); }
                    assert(verify::entry_diagnostic_ids(before.rules@)[j] == verify::entry_diagnostic_ids(entry.rules@)[j]);
                }
                assert(verify::entry_diagnostic_ids(self.rules@) =~= verify::entry_diagnostic_ids(entry.rules@));
                verify::lemma_policy_entries_frame_facts(entry.rules@, self.rules@);
                assert(verify::policy_wf(*self));
                assert(verify::policy_frame(entry, *self));
                assert(self.input@ == Some(_tx@));
                assert(books::transaction_frame(&*self.store, self.compilation@, raw::history_snapshot(*history), self.input@.unwrap()));
                assert(books::encode_result(self.input@.unwrap(), *probe, Ok(encoded)));
                assert(exists|n: NumericEvent| #[trigger] books::encode_result(self.input@.unwrap(), *probe, Ok(n)));
                assert(policy_input_result(*self, *history, *probe, Ok(Some(index))));
            }
            let violated = match answer? {
                None => false,
                Some(inside) => match mode {
                    RuleMode::Forbid => inside,
                    RuleMode::Require => !inside,
                },
            };
            if violated {
                return Ok(Some(index));
            }
            index += 1;
        }
        proof! {
            compiled::lemma_no_violation_permits(verify::policy_sources(entry), *probe, raw::raw_events(*history));
        }
        Ok(None)
    }
}

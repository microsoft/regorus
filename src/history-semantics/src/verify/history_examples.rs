// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Record-level policy examples and the numeric fold, answer, and cache transactions.

use super::history_algebra::{self as algebra, src_sem};
use crate::compile::verify as source;
use crate::progress::{CompiledPair, verify as progress};
use crate::runtime::RuleRuntime;
use crate::runtime::verify::{self as cache, HistorySnapshots};
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use history_store::cache::HistoryCursor;
use history_store::history::StoredHistory;
use history_store::store::{Event, HistoryStore};
use history_syntax::syntax::Component;
use junco_core::flat::FlatPair;
use junco_core::kernel::verify as model;
use junco_core::kernel::{Bindings, KernelResult, RegexId};
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
use junco_core::verify::history_specs::{
    self as language, EventView, Head, HeadField, Regex, SrcTest, Subst, Term,
};
use vstd::prelude::*;

verus! {
broadcast use junco_core::kernel::verify::group_kernel_views;

pub open spec fn event(principal: nat, action: nat, resource: nat) -> EventView {
    seq![principal, action, resource]
}

pub open spec fn any_head() -> Head {
    seq![HeadField::Any, HeadField::Any, HeadField::Any]
}

pub open spec fn release_head() -> Head {
    seq![HeadField::Bind, HeadField::Constant(3), HeadField::Bind]
}

pub open spec fn prior_edit_test() -> SrcTest {
    SrcTest::And(seq![
        SrcTest::Eq(Component(0), Term::Variable(Component(0))),
        SrcTest::Eq(Component(1), Term::Constant(2)),
        SrcTest::Eq(Component(2), Term::Variable(Component(2))),
    ])
}

pub open spec fn prior_edit_tail() -> Regex<SrcTest> {
    Regex::Concat(seq![Regex::All, Regex::Test(prior_edit_test()), Regex::All])
}

pub proof fn epsilon_versus_test_true_on_empty_history(request: EventView)
    requires request.len() == 3,
    ensures language::pair_lang(any_head(), Regex::Epsilon, request, Seq::empty()),
        !language::pair_lang(any_head(), Regex::Test(SrcTest::Bool(true)), request, Seq::empty()),
{
    let theta = event(0, 0, 0);
    language::lemma_pair_lang_substitutions(any_head(), Regex::Epsilon, request, Seq::empty(), theta);
    language::lemma_pair_lang_substitutions(any_head(), Regex::Test(SrcTest::Bool(true)), request, Seq::empty(), theta);
}

pub proof fn candidate_bindings_are_fixed_and_domain_scoped(principal: nat, resource: nat)
    ensures language::head_match(release_head(), event(principal, 3, resource), event(principal, 0, resource))
            == (principal != 0 && resource != 0),
        language::src_test_holds(event(principal, 0, resource), prior_edit_test(), event(principal, 2, resource)),
        forall|other: nat| other != principal ==> !language::src_test_holds(
            event(principal, 0, resource), prior_edit_test(), event(other, 2, resource)),
        forall|other: nat| other != resource ==> !language::src_test_holds(
            event(principal, 0, resource), prior_edit_test(), event(principal, 2, other)),
{
    reveal_with_fuel(language::src_test_holds, 3);
    let children = prior_edit_test()->And_0;
    assert forall|i: int| 0 <= i < children.len() implies language::src_test_holds(
        event(principal, 0, resource), children[i], event(principal, 2, resource)) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

pub proof fn numeric_prior_edit_grants_matching_release(principal: nat, resource: nat)
    ensures language::pair_lang(release_head(), prior_edit_tail(),
        event(principal, 3, resource), seq![event(principal, 2, resource)]) == (principal != 0 && resource != 0),
{
    candidate_bindings_are_fixed_and_domain_scoped(principal, resource);
    let theta = event(principal, 0, resource);
    if principal == 0 || resource == 0 {
        assert forall|s: Subst| !language::head_match(release_head(), event(principal, 3, resource), s) by {
            if language::head_match(release_head(), event(principal, 3, resource), s) {
                assert(language::head_field_match(HeadField::Bind, principal, s[0]));
                assert(language::head_field_match(HeadField::Bind, resource, s[2]));
            }
        }
        return;
    }
    let history = seq![event(principal, 2, resource)];
    let empty = Seq::<EventView>::empty();
    let singleton = seq![empty];
    singleton.lemma_flatten_one_element();
    singleton.lemma_flatten_push(history);
    singleton.push(history).lemma_flatten_push(empty);
    let parts = singleton.push(history).push(empty);
    assert(parts.flatten() =~= history);
    let children = prior_edit_tail()->Concat_0;
    assert forall|i: int| 0 <= i < children.len()
        implies language::numeric_lang(src_sem(theta), children[i], parts[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert(language::numeric_lang(src_sem(theta), prior_edit_tail(), history));
    language::lemma_pair_lang_substitutions(release_head(), prior_edit_tail(),
        event(principal, 3, resource), history, theta);
}

pub proof fn same_event_differs_under_candidate_bindings(principal: nat, other: nat, resource: nat)
    requires principal != other,
    ensures language::src_test_holds(event(principal, 0, resource), prior_edit_test(), event(principal, 2, resource)),
        !language::src_test_holds(event(other, 0, resource), prior_edit_test(), event(principal, 2, resource)),
{
    candidate_bindings_are_fixed_and_domain_scoped(principal, resource);
    candidate_bindings_are_fixed_and_domain_scoped(other, resource);
}

pub proof fn mandatory_field_neq_is_eq_complement(theta: Subst, field: Component, value: nat, request: EventView)
    ensures language::src_test_holds(theta, SrcTest::Neq(field, Term::Constant(value)), request)
        == !language::src_test_holds(theta, SrcTest::Eq(field, Term::Constant(value)), request),
{ }

pub proof fn empty_regex_lists_keep_their_identities(theta: Subst, history: Seq<EventView>)
    ensures language::numeric_lang(src_sem(theta), Regex::Concat(Seq::empty()), history) == (history.len() == 0),
        !language::numeric_lang(src_sem(theta), Regex::Union(Seq::empty()), history),
        language::numeric_lang(src_sem(theta), Regex::Intersect(Seq::empty()), history),
{
    algebra::lemma_parts_concat_nil(src_sem(theta), history);
}

pub proof fn regex_not_is_not_one_event_neq(theta: Subst, first: EventView, second: EventView)
    ensures language::numeric_lang(src_sem(theta), Regex::Not(Box::new(Regex::Test(SrcTest::Bool(true)))), seq![first, second]),
        !language::numeric_lang(src_sem(theta), Regex::Test(SrcTest::Bool(false)), seq![first, second]),
{
    reveal_with_fuel(language::numeric_lang, 2);
    assert(seq![first, second].len() == 2);
}

pub proof fn star_accepts_two_typed_events(theta: Subst, first: EventView, second: EventView)
    ensures language::numeric_lang(src_sem(theta), Regex::Star(Box::new(Regex::Test(SrcTest::Bool(true)))), seq![first, second]),
{
    let item = Regex::Test(SrcTest::Bool(true));
    algebra::lemma_parts_star_single(src_sem(theta), item, seq![first]);
    algebra::lemma_parts_star_single(src_sem(theta), item, seq![second]);
    algebra::lemma_parts_star_join(src_sem(theta), item, seq![first], seq![second]);
    assert(seq![first] + seq![second] =~= seq![first, second]);
}

/// The same production bodies used by HISTORY_STEP implement the typed decision.
pub(crate) fn fold_decision<L: Limits>(
    pair: &mut CompiledPair, residual: RegexId, events: &[Event], bindings: &Bindings,
    limits: &mut L, world: &mut ObservationWorld,
) -> (result: KernelResult<bool>)
    requires progress::pair_wf(*old(pair)),
        residual@ < (*old(pair)).store.graph().regexes.len(),
    ensures progress::pair_wf(*final(pair)),
        progress::pair_frame(*old(pair), *final(pair)),
        result matches Ok(answer) ==> answer == model::regex_lang(
            (*old(pair)).store.graph(), bindings@, residual@, history_store::store::verify::events_view(events@)),
{
    hide(language::numeric_lang);
    hide(model::lift_regex);
    hide(model::test_holds);
    proof {
        assert(model::graph_wf((*pair).store.graph()));
    }
    let ghost entry = *pair;
    let rlimit = limits.rlimit();
    let out = pair.fold::<true, L>(residual, events, bindings, rlimit, limits, world)?;
    proof {
        let graph = (*pair).store.graph();
        let word = history_store::store::verify::events_view(events@);
        assert(progress::residual_folds(*pair, bindings@, residual, word, out));
        assert(model::regex_lang(graph, bindings@, out@, Seq::<EventView>::empty())
            == model::regex_lang(graph, bindings@, residual@, Seq::<EventView>::empty() + word));
        assert(Seq::<EventView>::empty() + word =~= word);
        language::lemma_nullable_iff_nil(model::gsem(bindings@), model::lift_regex(graph, out@));
        model::lemma_graph_wf_elim(entry.store.graph());
        model::lemma_lift_regex_stable(entry.store.graph(), graph, residual@);
        assert(language::nullable(model::lift_regex(graph, out@))
            == model::regex_lang(entry.store.graph(), bindings@, residual@, word));
    }
    let ghost folded = *pair;
    let answer = pair.answer(out, limits, world)?;
    proof {
        assert((*pair).store.graph() == folded.store.graph());
        assert(progress::pair_frame(entry, *pair));
    }
    Ok(answer)
}

pub(crate) proof fn cache_rejects_wrong_residual(
    pair: CompiledPair, cursor: HistoryCursor, snapshots: HistorySnapshots,
)
    requires progress::pair_wf(pair),
        pair.root@ == pair.store.graph().constants.empty,
        cursor.residual@ == pair.store.graph().constants.all,
        snapshots.contains_key((cursor.history, cursor.revision)),
        cursor.consumed <= cursor.target_len <= snapshots[(cursor.history, cursor.revision)].len(),
        language::event_wf(cursor.bindings@, cursor.bindings@.len()),
    ensures !cache::cursor_matches_snapshot(pair, cursor, snapshots),
        !cache::cursor_cache_wf(pair, seq![cursor], snapshots),
{
    let graph = pair.store.graph();
    let empty = Seq::<EventView>::empty();
    let suffix = snapshots[(cursor.history, cursor.revision)].subrange(
        cursor.target_len - cursor.consumed, cursor.target_len as int);
    model::lemma_graph_wf_elim(graph);
    assert(model::lift_regex(graph, pair.root@) == Regex::Empty);
    assert(model::lift_regex(graph, cursor.residual@) == Regex::All);
    assert(model::regex_lang(graph, cursor.bindings@, cursor.residual@, empty));
    assert(!model::regex_lang(graph, cursor.bindings@, pair.root@, empty + suffix));
    if cache::cursor_matches_snapshot(pair, cursor, snapshots) {
        assert(model::regex_lang(graph, cursor.bindings@, cursor.residual@, empty)
            == model::regex_lang(graph, cursor.bindings@, pair.root@, empty + suffix));
    }
    if cache::cursor_cache_wf(pair, seq![cursor], snapshots) {
        assert(seq![cursor][0] == cursor);
        assert(cache::cursor_matches_snapshot(pair, seq![cursor][0], snapshots));
    }
}

/// Cache selection and every batch use the production transaction bodies.
pub(crate) fn cached_decision<L: Limits>(
    runtime: &mut RuleRuntime, bindings: &Bindings, stored: &StoredHistory,
    target_len: usize, batch_size: usize, limits: &mut L, world: &mut ObservationWorld,
) -> (result: KernelResult<bool>)
    requires cache::cursor_cache_wf(old(runtime).pair, old(runtime).cursors@, old(runtime).snapshots@),
        cache::snapshot_compatible(old(runtime).snapshots@, stored.id(), stored.revision(),
            stored@.events),
        language::event_wf(bindings@, bindings@.len()), batch_size > 0, target_len <= stored@.events.len(),
    ensures cache::cursor_cache_wf(final(runtime).pair, final(runtime).cursors@, final(runtime).snapshots@),
        progress::pair_frame(old(runtime).pair, final(runtime).pair),
        final(runtime).spec_store() == old(runtime).spec_store(),
        result matches Ok(answer) ==> answer == model::regex_lang(
            old(runtime).pair.store.graph(), bindings@, old(runtime).pair.root@,
            stored@.events.take(target_len as int)),
{
    hide(language::numeric_lang);
    hide(model::lift_regex);
    hide(model::test_holds);
    reveal(cache::runtime_wf);
    reveal(cache::resume_requires);
    reveal(cache::resume_ensures);
    reveal(cache::advance_requires);
    reveal(cache::advance_ensures);
    proof { history_store::history::lemma_stored_history_view(*stored); }
    let ghost entry = runtime.pair;
    let mut cursor = runtime.resume_cursor(bindings, stored, target_len);
    loop
        invariant entry == old(runtime).pair,
            runtime.store == old(runtime).store,
            progress::pair_wf(entry),
            cache::cursor_cache_wf(runtime.pair, runtime.cursors@, runtime.snapshots@),
            progress::pair_frame(entry, runtime.pair),
            runtime.snapshots@.contains_key((stored.id(), stored.revision())),
            runtime.snapshots@[(stored.id(), stored.revision())] == stored@.events,
            cache::batch_matches_snapshot(runtime.pair, cursor, stored.id(), stored.revision(),
                *bindings, runtime.snapshots@),
            cursor.target_len == target_len, cursor.consumed <= target_len <= stored@.events.len(),
            language::event_wf(bindings@, bindings@.len()), batch_size > 0,
        decreases target_len - cursor.consumed,
    {
        proof {
            history_store::history::lemma_stored_history_view(*stored);
            cache::lemma_snapshot_compatible_intro(runtime.snapshots@, stored.id(), stored.revision(), stored@.events);
        }
        let ghost batch_entry = runtime.pair;
        let ghost consumed = cursor.consumed;
        let result = runtime.advance_cursor(&mut cursor, bindings, stored,
            target_len, batch_size, limits, world);
        proof {
            let first = entry.store.graph();
            let last = runtime.pair.store.graph();
            assert(first.tests.is_prefix_of(last.tests));
            assert(first.regexes.is_prefix_of(last.regexes));
            assert(first.transitions.is_prefix_of(last.transitions));
            assert(progress::pair_frame(entry, runtime.pair));
            // Only the table facts: `unique_nodes` adds a quadratic `no_duplicates` matching loop.
            assert(model::tables_wf(first)) by { model::lemma_graph_wf_elim(first); }
            model::lemma_lift_regex_stable(first, batch_entry.store.graph(), entry.root@);
        }
        match result {
            Err(error) => return Err(error),
            Ok(Some(answer)) => return Ok(answer),
            Ok(None) => {
                proof {
                    language::lemma_selected_end(consumed as nat, target_len as nat, batch_size as nat);
                    assert(consumed < target_len);
                    assert(consumed < cursor.consumed);
                }
            },
        }
    }
}

/// Construction and cache-backed decisions preserve the supplied numeric template's language.
pub(crate) fn template_cached_decision<L: Limits>(
    store: &Arc<HistoryStore>, template: &FlatPair<u64>, precompile: bool, bindings: &Bindings,
    stored: &StoredHistory, target_len: usize, batch_size: usize,
    limits: &mut L, world: &mut ObservationWorld,
) -> (result: KernelResult<bool>)
    requires language::event_wf(bindings@, bindings@.len()), batch_size > 0, target_len <= stored@.events.len(),
    ensures result matches Ok(answer) ==> answer == source::source_regex(
        *template, template.root as nat, bindings@,
        stored@.events.take(target_len as int)),
{
    hide(language::numeric_lang);
    hide(model::lift_regex);
    hide(model::test_holds);
    reveal(cache::constructor_result);
    reveal(cache::runtime_wf);
    let mut runtime = RuleRuntime::new(store, template, precompile, limits, world)?;
    proof {
        history_store::history::lemma_stored_history_view(*stored);
        cache::lemma_constructor_snapshot_compatible(runtime, *store, *template, *stored);
    }
    cached_decision(&mut runtime, bindings, stored, target_len, batch_size, limits, world)
}

/// The portable encoding endpoint reaches the same construction and cache transaction bodies.
pub(crate) fn flat_template_cached_decision<L: Limits>(
    store: &Arc<HistoryStore>, template: &FlatPair<u64>, precompile: bool, request: &Event,
    stored: &StoredHistory, target_len: usize, batch_size: usize,
    Ghost(candidate): Ghost<Seq<u64>>, Ghost(word): Ghost<Seq<Seq<u64>>>,
    limits: &mut L, world: &mut ObservationWorld,
) -> (result: KernelResult<Option<bool>>)
    requires junco_core::flat::verify::structural_wf(*template), batch_size > 0,
        target_len <= stored@.events.len(), junco_core::verify::encoding::event_representation(candidate, request@),
        junco_core::verify::encoding::word_representation(word, stored@.events.take(target_len as int)),
        forall|i: int| 0 <= i < word.len() ==> #[trigger] word[i].len() == candidate.len(),
    ensures result matches Ok(answer) ==> match answer {
        None => !junco_core::flat::verify::head_matches(template.head@, candidate,
            junco_core::verify::encoding::numeric_equality(), Some(0u64)),
        Some(accepted) => junco_core::flat::verify::head_matches(template.head@, candidate,
            junco_core::verify::encoding::numeric_equality(), Some(0u64))
            && accepted == junco_core::flat::verify::flat_lang(template.tests@, template.regexes@,
                template.root as nat, candidate, word, junco_core::verify::encoding::numeric_equality(), Some(0u64)),
    },
{
    proof { source::lemma_flat_head(*template, candidate, request@); }
    let bindings = match crate::runtime::RuleRuntime::bindings(template, request) {
        Some(bindings) => {
            proof { source::lemma_bindings_match(*template, *request, bindings); }
            bindings
        },
        None => {
            proof { source::lemma_head_rejects(*template, *request); }
            return Ok(None);
        },
    };
    proof { assert(language::event_wf(bindings@, bindings@.len())); }
    let accepted = template_cached_decision(store, template, precompile, &bindings,
        stored, target_len, batch_size, limits, world)?;
    proof {
        source::lemma_flat_regex(*template, template.root as nat, candidate, request@,
            word, stored@.events.take(target_len as int), bindings@);
    }
    Ok(Some(accepted))
}

/// The crate-internal cursor API, driven once from a fresh store: resume, advance to the stored
/// length, and read the answer against `runtime_accepts`.
fn numeric_runtime_readiness<L: Limits>(bindings: &Bindings,
    limits: &mut L, world: &mut ObservationWorld) -> Result<(), junco_core::HistoryError>
    requires language::event_wf(bindings@, bindings@.len()),
        1 <= bindings@.len() <= history_syntax::MAX_ARITY,
{
    let arity = bindings.arity();
    let owner = HistoryStore::new(arity);
    let store = history_store::store::borrow_numeric_owner(&owner);
    let handle = owner.new_history(limits, world)?;
    let record = store.history_record(&handle)?;
    let guard = record.read();
    let stored: &StoredHistory = &guard;
    let target = stored.len();
    let mut regexes = Vec::new();
    regexes.push(junco_core::flat::FlatRegex::All);
    let mut head = Vec::new();
    while head.len() < arity
        invariant head@.len() <= arity,
            forall|i: int| 0 <= i < head@.len() ==> head@[i] == junco_core::flat::FlatHead::<u64>::Bind,
        decreases arity - head@.len(),
    {
        head.push(junco_core::flat::FlatHead::<u64>::Bind);
    }
    let template = FlatPair {
        head,
        tests: Vec::new(), regexes, root: 0,
    };
    let mut state = RuleRuntime::new(&owner, &template, false, limits, world)?;
    let ghost constructed = state;
    proof {
        cache::lemma_constructor_runtime_wf(state, owner, template);
        cache::lemma_constructor_snapshot_compatible(state, owner, template, *stored);
        cache::lemma_resume_requires(state, *bindings, *stored, target);
    }
    let mut cursor = state.resume_cursor(bindings, stored, target);
    proof { cache::lemma_resume_can_advance(constructed, state, cursor, *bindings, *stored, target); }
    let ghost before = state;
    let ghost start = cursor;
    let answer = state.advance_cursor(&mut cursor, bindings, stored, target, target, limits, world);
    proof {
        cache::lemma_advance_result_facts(before, state, start, cursor, *bindings, *stored, target, target, answer);
        cache::lemma_runtime_frame_accepts(constructed, before, bindings@, stored@.events.take(target as int));
        assert(answer matches Ok(Some(accepted)) ==>
            accepted == cache::runtime_accepts(constructed, bindings@, stored@.events.take(target as int)));
        assert(answer != Err(junco_core::HistoryError::WrongHistoryOwner));
    }
    Ok(())
}

}

pub use records::{
    absent_field_makes_atom_false, head_variable_on_absent_field_is_mismatch,
    prior_edit_grants_matching_release,
};

pub mod records {
    use history_syntax::spec::records::*;
    use history_syntax::{Comparison, RuleMode};
    use junco_core::spec::semantics as sem;
    use junco_core::verify::dsl::{lemma_flatten_contains, lemma_head_pattern_at};
    use vstd::prelude::*;

    verus! {
    broadcast use vstd::seq::group_seq_lemmas;

    pub open spec fn action_record(action: Seq<char>) -> RecordView {
        map!["action"@ => ValueView::Str(action)]
    }

    pub open spec fn alice_doc(action: Seq<char>) -> RecordView {
        action_record(action).insert("principal"@, ValueView::Str("alice"@))
            .insert("resource"@, ValueView::Str("doc"@))
    }

    pub open spec fn eq(field: FieldView, pattern: PatternView) -> TestView {
        TestView::Atom { comparison: Comparison::Eq, pattern: AtomView { field, pattern } }
    }

    pub open spec fn somewhere(test: TestView) -> RegexView {
        RegexView::Concat(seq![RegexView::All, RegexView::Test(test), RegexView::All])
    }

    pub open spec fn require_prior_edit() -> RuleView {
        let p = PatternView::Variable("p"@);
        let r = PatternView::Variable("r"@);
        RuleView { mode: RuleMode::Require,
            head: seq![("action"@, PatternView::Constant(ValueView::Str("release"@))),
                ("principal"@, p), ("resource"@, r)],
            tail: somewhere(TestView::And(seq![eq("action"@, PatternView::Constant(ValueView::Str("edit"@))),
                eq("principal"@, p), eq("resource"@, r)])),
        }
    }

    pub proof fn prior_edit_grants_matching_release()
        ensures sem::rule_evaluation_view(require_prior_edit(), alice_doc("release"@), seq![alice_doc("edit"@)]) == Some(true),
            !sem::rule_violated_view(require_prior_edit(), alice_doc("release"@), seq![alice_doc("edit"@)]),
    {
        reveal_strlit("action"); reveal_strlit("principal"); reveal_strlit("resource");
        reveal_strlit("p"); reveal_strlit("r");
        let rule = require_prior_edit();
        let h = rule.head;
        let q = alice_doc("release"@);
        let edit = alice_doc("edit"@);
        assert forall|i: int, j: int| 0 <= i < j < h.len() implies
            (#[trigger] h[i]).0 != (#[trigger] h[j]).0 && sem::distinct_names(h[i].1, h[j].1) by {
            assert((i == 0 && (j == 1 || j == 2)) || (i == 1 && j == 2));
        }
        lemma_head_pattern_at(h, 1); lemma_head_pattern_at(h, 2);
        assert forall|i: int| 0 <= i < h.len() implies q.contains_key((#[trigger] h[i]).0)
            && sem::head_pattern_matches(h[i].1, q[h[i].0]) by { assert(i == 0 || i == 1 || i == 2); }
        let children = rule.tail->Concat_0;
        let test = children[1]->Test_0;
        let atoms = test->And_0;
        assert forall|i: int| 0 <= i < atoms.len() implies sem::test_sem(atoms[i], h, q, edit) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        let nil = Seq::<RecordView>::empty();
        let word = seq![edit];
        let singleton = seq![nil];
        let parts = singleton.push(word).push(nil);
        singleton.lemma_flatten_one_element();
        singleton.lemma_flatten_push(word);
        singleton.push(word).lemma_flatten_push(nil);
        assert(parts.flatten() =~= word);
        assert forall|i: int| 0 <= i < children.len() implies sem::lang(children[i], h, q, parts[i]) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        assert(sem::lang(rule.tail, h, q, word));
    }

    pub open spec fn nonpublic_label() -> TestView {
        TestView::Atom { comparison: Comparison::Neq, pattern: AtomView { field: "label"@,
            pattern: PatternView::Constant(ValueView::Str("public"@)) } }
    }

    pub proof fn absent_field_makes_atom_false(head: HeadView, candidate: RecordView)
        ensures !sem::test_sem(nonpublic_label(), head, candidate, action_record("read"@)),
            !sem::lang(somewhere(nonpublic_label()), head, candidate, seq![action_record("read"@)]),
    {
        reveal_strlit("action"); reveal_strlit("label");
        let read = action_record("read"@);
        let word = seq![read];
        let children = somewhere(nonpublic_label())->Concat_0;
        assert forall|parts: Seq<Seq<RecordView>>| parts.len() == children.len() && word == parts.flatten()
            implies !(forall|i: int| 0 <= i < children.len() ==> sem::lang(children[i], head, candidate, parts[i])) by {
            if sem::lang(children[1], head, candidate, parts[1]) {
                let e = parts[1][0];
                assert(parts[1].contains(e));
                lemma_flatten_contains(parts, e);
                assert(word.contains(e));
                assert(e == read);
            }
        }
    }

    pub proof fn head_variable_on_absent_field_is_mismatch(rule: RuleView, i: int,
        candidate: RecordView, history: Seq<RecordView>)
        requires 0 <= i < rule.head.len(), rule.head[i].1 is Variable,
            !candidate.contains_key(rule.head[i].0),
        ensures sem::rule_evaluation_view(rule, candidate, history) is None,
            !sem::rule_violated_view(rule, candidate, history),
    {
        assert(!sem::head_matches(rule.head, candidate));
    }
    }
}

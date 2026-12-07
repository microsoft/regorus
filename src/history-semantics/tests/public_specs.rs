#![cfg(all(verus_keep_ghost, feature = "runtime"))]

extern crate alloc;

use alloc::{boxed::Box, string::String, sync::Arc, vec::Vec};
use history_semantics::compiled_rule::{CompiledRule, verify as compiled};
use history_semantics::policy::evaluate::verify as policy;
use history_semantics::policy::rule::verify::diagnostic_output;
use history_semantics::policy::trace::verify as trace;
use history_semantics::policy::{CompiledPolicy, PolicyDecision, TracePolicy, TraceRule};
use history_semantics::validator::{Decision, Validator};
use history_store::history::{History, verify as history};
use history_store::record::{Store, share_store, verify as books};
use history_store::store::{HistoryStore, verify as records};
use history_syntax::spec::records::{HeadView, RecordView, RegexView, TestView};
use history_syntax::{Component, Head, MAX_ARITY, Record, RegexExpr, Rule, RuleMode, Value};
use junco_core::event::Request;
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
use junco_core::spec::semantics as dsl;
use junco_core::verify::history_specs;
use junco_core::{CompileError, HistoryError};
use vstd::prelude::*;
use vstd::view::DeepView;

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    junco_core::verify::dsl::lemma_rule_views_index};

// Named lookup returns the first value, and absence is distinguishable from any value.
fn named_projection<'a>(record: &'a Record, field: &str) -> (result: Option<&'a Value>)
    ensures match result { Some(value) => record@.contains_key(field@) && record@[field@] == value@,
        None => !record@.contains_key(field@) },
{ record.get(field) }

fn vec_history(events: Vec<Record>) -> (result: Result<History, HistoryError>)
    ensures result matches Ok(value) ==> history::history_wf(value)
        && history::raw_events(value) == events@
        && history::store_of(value).config().mlimit is None && history::evicted(value) == 0
        && value.spec_numeric().spec_revision() == 0,
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    proof { history_specs::lemma_vec_into_iter_yields(events); }
    let value = History::from_events(store, events)?;
    proof { history::lemma_initialized_history_facts(value, store); }
    Ok(value)
}

// Scoped record rules cannot manufacture structural or scope errors.
fn scoped_production_compile(source: Rule)
    -> (result: Result<CompiledRule, CompileError>)
    requires dsl::head_scoped(source.head@),
        dsl::regex_scoped(source.tail@, source.head@),
    ensures history_specs::no_invariant_compile_failure(result),
        !(result matches Err(CompileError::VariableFieldConflict { .. })),
        !(result matches Err(CompileError::UnboundVariable { .. })),
        !(result matches Err(CompileError::Runtime(HistoryError::InvalidPolicy { .. }))),
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    CompiledRule::new(store, source)
}

// One executable client is universally instantiated over all five truth-table cases.
fn compiled_truth_table(
    head: Head, mode: RuleMode, universal: bool, events: Vec<Record>, candidate: &Record,
) -> (result: Result<(History, CompiledRule, Result<Option<bool>, HistoryError>), CompileError>)
    ensures result matches Ok((value, rule, answer)) ==>
        history::raw_events(value) == events@
        && compiled::source_rule(rule) == (Rule { mode, head,
            tail: if universal { RegexExpr::All } else { RegexExpr::Empty } })
        && answer != Err(HistoryError::WrongHistoryOwner)
        && history_specs::no_invariant_failure(answer)
        && (answer matches Ok(option) ==>
            option == (if dsl::head_matches(head@, candidate@) {
                Some(universal)
            } else { None }))
        && (answer is Ok ==> dsl::rule_violated(compiled::source_rule(rule)@, *candidate, events@)
            == (dsl::head_matches(head@, candidate@)
                && match mode { RuleMode::Require => !universal, RuleMode::Forbid => universal })),
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let owner = share_store(&store);
    proof { books::lemma_same_store_owner_identity(store, owner); }
    proof { history_specs::lemma_vec_into_iter_yields(events); }
    let value = History::from_events(owner, events)?;
    let tail = if universal { RegexExpr::All } else { RegexExpr::Empty };
    let source = Rule::new(mode, head, tail);
    let ghost original = source;
    let mut rule = CompiledRule::new(store, source)?;
    proof {
        history::lemma_initialized_history_facts(value, owner);
        compiled::lemma_constructed_decision(rule, original, store, value);
    }
    let ghost before = rule;
    let answer = rule.accepts_history(&value, candidate);
    proof {
        compiled::lemma_decision_result_facts(before, rule, value, *candidate, answer);
        if answer is Ok {
            assert(answer == Ok(dsl::rule_evaluation(original@, *candidate, events@)));
        }
    }
    Ok((value, rule, answer))
}

fn five_decision_cases(mismatch: Head, require_all: Head, forbid_all: Head,
    require_empty: Head, forbid_empty: Head, candidate: &Record) -> Result<(), CompileError>
    requires !dsl::head_matches(mismatch@, candidate@),
        dsl::head_matches(require_all@, candidate@),
        dsl::head_matches(forbid_all@, candidate@),
        dsl::head_matches(require_empty@, candidate@),
        dsl::head_matches(forbid_empty@, candidate@),
{
    let (value, rule, answer) = compiled_truth_table(mismatch, RuleMode::Require, false, Vec::new(), candidate)?;
    assert(answer is Ok ==> answer == Ok(None));
    assert(answer is Ok ==> !dsl::rule_violated(compiled::source_rule(rule)@, *candidate, history::raw_events(value)));
    let (value, rule, answer) = compiled_truth_table(require_all, RuleMode::Require, true, Vec::new(), candidate)?;
    assert(answer is Ok ==> answer == Ok(Some(true)));
    assert(answer is Ok ==> !dsl::rule_violated(compiled::source_rule(rule)@, *candidate, history::raw_events(value)));
    let (value, rule, answer) = compiled_truth_table(forbid_all, RuleMode::Forbid, true, Vec::new(), candidate)?;
    assert(answer is Ok ==> answer == Ok(Some(true)));
    assert(answer is Ok ==> dsl::rule_violated(compiled::source_rule(rule)@, *candidate, history::raw_events(value)));
    let (value, rule, answer) = compiled_truth_table(require_empty, RuleMode::Require, false, Vec::new(), candidate)?;
    assert(answer is Ok ==> answer == Ok(Some(false)));
    assert(answer is Ok ==> dsl::rule_violated(compiled::source_rule(rule)@, *candidate, history::raw_events(value)));
    let (value, rule, answer) = compiled_truth_table(forbid_empty, RuleMode::Forbid, false, Vec::new(), candidate)?;
    assert(answer is Ok ==> answer == Ok(Some(false)));
    assert(answer is Ok ==> !dsl::rule_violated(compiled::source_rule(rule)@, *candidate, history::raw_events(value)));
    Ok(())
}

// An empty table never selects a diagnostic, even when candidate validation fails.
fn empty_policy(events: Vec<Record>, candidate: &Record)
    -> (result: Result<(CompiledPolicy<()>, Result<PolicyDecision, HistoryError>), CompileError>)
    ensures result matches Ok((state, answer)) ==>
        policy::policy_sources(state) == Seq::<Rule>::empty()
        && policy::policy_context_calls(state) == 0
        && policy::policy_diagnostic_calls(state) == 0
        && (answer is Ok ==> answer == Ok(PolicyDecision::Grant)),
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let owner = share_store(&store);
    proof { history_specs::lemma_vec_into_iter_yields(events); }
    let value = History::from_events(owner, events)?;
    let rules = Vec::<history_semantics::policy::PolicyRule<()>>::new();
    let mut state = CompiledPolicy::new(store, rules)?;
    proof { policy::lemma_policy_wf(state); }
    let ghost before = state;
    let context = || ();
    let answer = state.decide(&value, candidate, context);
    proof { policy::lemma_policy_decision_result_facts(before, state, value, *candidate, answer); }
    Ok((state, answer))
}

// Both rules violate. Selection is by index, without assuming distinct callback identities.
fn trace_first_diagnostic<D0: Fn(&Record) -> (String, Vec<String>) + Send + Sync + 'static,
    D1: Fn(&Record) -> (String, Vec<String>) + Send + Sync + 'static>(
    first_head: Head, second_head: Head, events: Vec<Record>, candidate: &Record,
    first_diagnostic: D0, second_diagnostic: D1,
) -> (result: Result<(History, TracePolicy, Result<PolicyDecision, HistoryError>), CompileError>)
    requires dsl::head_matches(first_head@, candidate@),
        dsl::head_matches(second_head@, candidate@),
        forall|argument: &Record| call_requires(first_diagnostic, (argument,)),
        forall|argument: &Record| call_requires(second_diagnostic, (argument,)),
    ensures result matches Ok((value, state, answer)) ==>
        history::raw_events(value) == events@
        && trace::trace_sources(state) == seq![
            Rule { mode: RuleMode::Forbid, head: first_head, tail: RegexExpr::All },
            Rule { mode: RuleMode::Require, head: second_head, tail: RegexExpr::Empty }]
        && trace::trace_diagnostic_ids(state) == seq![
            trace::trace_callback_identity(first_diagnostic), trace::trace_callback_identity(second_diagnostic)]
        && answer != Err(HistoryError::WrongHistoryOwner)
        && match answer {
            Err(_) => trace::trace_context_calls(state) == 0 && trace::trace_diagnostic_calls(state) == 0,
            Ok(PolicyDecision::Grant) => false,
            Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) =>
                trace::trace_context_calls(state) == 1 && trace::trace_diagnostic_calls(state) == 1
                && trace::trace_selected_index(state) == 0
                && trace::trace_selected_diagnostic_id(state) == trace::trace_callback_identity(first_diagnostic)
                && diagnostic_output(trace::trace_callback_identity(first_diagnostic), *candidate,
                    failed_precondition@, allowed_fixes.deep_view())
                && exists|argument: &Record| *argument == *candidate
                    && call_ensures(first_diagnostic, (argument,), (failed_precondition, allowed_fixes)),
        },
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let owner = share_store(&store);
    proof { books::lemma_same_store_owner_identity(store, owner); }
    proof { history_specs::lemma_vec_into_iter_yields(events); }
    let value = History::from_events(owner, events)?;
    proof { history::lemma_initialized_history_facts(value, owner); }
    let first = Rule::new(RuleMode::Forbid, first_head, RegexExpr::All);
    let second = Rule::new(RuleMode::Require, second_head, RegexExpr::Empty);
    let ghost first_source = first;
    let ghost second_source = second;
    proof {
        assert(first_source.tail@ == RegexView::All);
        assert(second_source.tail@ == RegexView::Empty);
        assert(dsl::lang(first_source.tail@, first_head@, candidate@,
            dsl::history_view(events@)));
        assert(!dsl::lang(second_source.tail@, second_head@, candidate@,
            dsl::history_view(events@)));
        assert(dsl::rule_evaluation(first_source@, *candidate, events@) == Some(true));
        assert(dsl::rule_evaluation(second_source@, *candidate, events@) == Some(false));
        assert(dsl::rule_violated(first_source@, *candidate, events@));
        assert(dsl::rule_violated(second_source@, *candidate, events@));
    }
    let first = TraceRule::new(first, first_diagnostic);
    let second = TraceRule::new(second, second_diagnostic);
    let ghost first_rule = first;
    proof {
        assert forall|value: Record, output: (String, Vec<String>)|
            #[trigger] diagnostic_output(trace::trace_rule_diagnostic_id(first_rule), value, output.0@, output.1.deep_view())
            implies exists|argument: &Record| *argument == value && call_ensures(first_diagnostic, (argument,), output) by {}
    }
    let mut rules = Vec::new();
    rules.push(first);
    rules.push(second);
    proof { history_specs::lemma_vec_into_iter_yields(rules); }
    let ghost items = rules@;
    let mut state = TracePolicy::new(store, rules)?;
    proof {
        assert(trace::trace_sources(state)
            == items.map(|i: int, item: TraceRule| trace::trace_rule_source(item)));
        assert(trace::trace_diagnostic_ids(state)
            == items.map(|i: int, item: TraceRule| trace::trace_rule_diagnostic_id(item)));
        assert(trace::trace_sources(state) =~= seq![first_source, second_source]);
        assert(trace::trace_diagnostic_ids(state) =~= seq![
            trace::trace_callback_identity(first_diagnostic), trace::trace_callback_identity(second_diagnostic)]);
        assert(trace::trace_context_calls(state) == 0);
        assert(trace::trace_diagnostic_calls(state) == 0);
        assert(trace::trace_store(state) == store);
        assert(books::same_store_owner(trace::trace_store(state), history::store_of(value)));
    }
    let ghost before = state;
    let ghost raw_before = history::raw_events(value);
    let answer = state.decide(&value, candidate);
    proof {
        trace::lemma_trace_decision_result_facts(before, state, value, *candidate, answer);
        assert(history::raw_events(value) == raw_before);
        if let Ok(PolicyDecision::Grant) = answer {
            assert(dsl::rule_views(trace::trace_sources(before))[0] == first_source@);
            assert(dsl::policy_denies(dsl::rule_views(trace::trace_sources(before)), *candidate, events@));
            assert(false);
        }
        if let Ok(PolicyDecision::Deny { ref failed_precondition, ref allowed_fixes }) = answer {
            let index = trace::trace_selected_index(state) as int;
            assert(dsl::least_violation(dsl::rule_views(trace::trace_sources(before)), *candidate, history::raw_events(value), index));
            assert(0 <= index < 2);
            if index != 0 {
                assert(0 <= 0 < index);
                assert(!dsl::rule_violated(trace::trace_sources(before)[0]@, *candidate, events@));
                assert(false);
            }
            assert(trace::trace_selected_index(state) == 0);
            assert(diagnostic_output(trace::trace_rule_diagnostic_id(first_rule), *candidate,
                failed_precondition@, allowed_fixes.deep_view()));
            let output = (*failed_precondition, *allowed_fixes);
            assert(diagnostic_output(trace::trace_rule_diagnostic_id(first_rule), *candidate, output.0@, output.1.deep_view()));
            assert(exists|argument: &Record| *argument == *candidate
                && call_ensures(first_diagnostic, (argument,), (*failed_precondition, *allowed_fixes)));
        }
    }
    Ok((value, state, answer))
}

fn validator_transaction<M>(head: Head, universal: bool, request: Request<M>)
    -> (result: Result<(Validator, Result<Decision<M>, HistoryError>), CompileError>)
    requires dsl::head_matches(head@, request.event@),
    ensures result matches Ok((state, answer)) ==> state.wf()
        && match answer {
            Ok(Decision::Grant(grant)) => universal && grant.event == request.event
                && grant.metadata == request.metadata
                && history::same_rows(state@.history, seq![request.event]),
            Ok(Decision::Denied(denial)) => !universal && denial.event == request.event
                && denial.mode == RuleMode::Require
                && denial.index == 0
                && state@.history == Seq::<Record>::empty(),
            Err(_) => state@.history == Seq::<Record>::empty(),
        },
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let mut builder = Validator::builder(store);
    let tail = if universal { RegexExpr::All } else { RegexExpr::Empty };
    let rule = Rule::new(RuleMode::Require, head, tail);
    let ghost source = rule;
    builder.add_rule(rule)?;
    proof { assert(builder.rules() =~= seq![source@]); }
    let mut state = builder.finish()?;
    let ghost before = state;
    proof {
        assert(before@.rules == seq![source@]);
        assert(before@.history == Seq::<Record>::empty());
        assert(source.tail@ == if universal { RegexView::All } else { RegexView::Empty });
        assert(dsl::lang(source.tail@, head@, request.event@,
            dsl::history_view(Seq::<Record>::empty())) == universal);
        assert(dsl::rule_evaluation(source@, request.event, Seq::<Record>::empty()) == Some(universal));
        assert(dsl::rule_violated(source@, request.event, Seq::<Record>::empty()) == !universal);
    }
    let answer = state.check(request);
    proof {
        match answer {
            Ok(Decision::Grant(_)) => {
                if !universal {
                    assert(before@.rules[0] == source@);
                    assert(dsl::rule_violated(before@.rules[0], request.event, before@.history));
                    assert(dsl::policy_denies(before@.rules, request.event, before@.history));
                }
                assert(state@.history.len() == 1);
                assert(state@.history[0].field_seq() == request.event.field_seq());
            },
            Ok(Decision::Denied(ref denial)) => {
                let index = denial.index as int;
                assert(index == 0);
                assert(dsl::rule_violated(before@.rules[0], request.event, before@.history));
            },
            Err(_) => {},
        }
    }
    Ok((state, answer))
}

fn trace_observations(rules: Vec<TraceRule>, events: Vec<Record>, candidate: &Record)
    -> (result: Result<(History, TracePolicy, Result<PolicyDecision, HistoryError>), CompileError>)
    ensures result matches Ok((value, state, answer)) ==>
        history::raw_events(value) == events@
        && trace::trace_sources(state) == rules@.map(|i: int, item: TraceRule| trace::trace_rule_source(item))
        && trace::trace_diagnostic_ids(state) == rules@.map(|i: int, item: TraceRule| trace::trace_rule_diagnostic_id(item))
        && match answer {
            Err(_) => trace::trace_context_calls(state) == 0 && trace::trace_diagnostic_calls(state) == 0,
            Ok(PolicyDecision::Grant) => trace::trace_context_calls(state) == 0
                && trace::trace_diagnostic_calls(state) == 0
                && (dsl::policy_permits(dsl::rule_views(trace::trace_sources(state)), *candidate, events@)),
            Ok(PolicyDecision::Deny { failed_precondition, allowed_fixes }) =>
                trace::trace_context_calls(state) == 1 && trace::trace_diagnostic_calls(state) == 1
                && trace::trace_selected_index(state) < rules@.len()
                && trace::trace_selected_diagnostic_id(state)
                    == trace::trace_rule_diagnostic_id(rules@[trace::trace_selected_index(state) as int])
                && diagnostic_output(trace::trace_selected_diagnostic_id(state), *candidate,
                    failed_precondition@, allowed_fixes.deep_view())
                && (dsl::least_violation(dsl::rule_views(trace::trace_sources(state)), *candidate, events@,
                        trace::trace_selected_index(state) as int)),
        },
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let owner = share_store(&store);
    proof {
        history_specs::lemma_vec_into_iter_yields(events);
        history_specs::lemma_vec_into_iter_yields(rules);
    }
    let value = History::from_events(owner, events)?;
    proof { history::lemma_initialized_history_facts(value, owner); }
    let ghost items = rules@;
    let mut state = TracePolicy::new(store, rules)?;
    proof {
        assert(history::raw_events(value) == events@);
        assert(trace::trace_sources(state)
            == items.map(|i: int, item: TraceRule| trace::trace_rule_source(item)));
        assert(trace::trace_diagnostic_ids(state)
            == items.map(|i: int, item: TraceRule| trace::trace_rule_diagnostic_id(item)));
        assert(trace::trace_sources(state).len() == items.len());
        assert(trace::trace_context_calls(state) == 0);
        assert(trace::trace_diagnostic_calls(state) == 0);
    }
    let ghost before = state;
    let ghost raw_before = history::raw_events(value);
    let answer = state.decide(&value, candidate);
    proof {
        trace::lemma_trace_decision_result_facts(before, state, value, *candidate, answer);
        assert(history::raw_events(value) == raw_before);
        match answer {
            Ok(PolicyDecision::Deny { .. }) => {
                let index = trace::trace_selected_index(state) as int;
                assert(0 <= index < items.len());
                assert(trace::trace_diagnostic_ids(before)[index] == trace::trace_rule_diagnostic_id(items[index]));
            },
            _ => {},
        }
    }
    Ok((value, state, answer))
}

fn last_state_change_helper(
    setter: history_syntax::TestExpr, stable: history_syntax::TestExpr,
    head: Ghost<HeadView>,
    candidate: Ghost<RecordView>,
    word: Ghost<Seq<RecordView>>,
) -> (tail: RegexExpr)
    ensures tail@ == RegexView::Concat(seq![RegexView::All, RegexView::Test(setter@),
        RegexView::Star(Box::new(RegexView::Test(stable@)))]),
        dsl::lang(tail@, head@, candidate@, word@) <==> exists|i: int| 0 <= i < word@.len()
            && dsl::test_sem(setter@, head@, candidate@, word@[i])
            && forall|j: int| i < j < word@.len() ==> dsl::test_sem(stable@, head@, candidate@, word@[j]),
{
    let ghost setter_view = setter@;
    let ghost stable_view = stable@;
    let tail = history_semantics::policy::last_state_change(setter, stable);
    proof { junco_core::verify::dsl::lemma_last_state_change_lang(setter_view, stable_view, head@, candidate@, word@); }
    tail
}

// Sparse record language facts do not require callback or interner assumptions.
proof fn last_state_change_cases(
    setter: TestView, stable: TestView, head: HeadView,
    candidate: RecordView, set: RecordView, kept: RecordView, broken: RecordView,
)
    requires dsl::test_sem(setter, head, candidate, set),
        dsl::test_sem(stable, head, candidate, kept),
        !dsl::test_sem(setter, head, candidate, broken),
        !dsl::test_sem(stable, head, candidate, broken),
    ensures
        !dsl::lang(RegexView::Concat(seq![RegexView::All, RegexView::Test(setter),
            RegexView::Star(Box::new(RegexView::Test(stable)))]), head, candidate, seq![]),
        dsl::lang(RegexView::Concat(seq![RegexView::All, RegexView::Test(setter),
            RegexView::Star(Box::new(RegexView::Test(stable)))]), head, candidate, seq![set, kept]),
        !dsl::lang(RegexView::Concat(seq![RegexView::All, RegexView::Test(setter),
            RegexView::Star(Box::new(RegexView::Test(stable)))]), head, candidate, seq![set, broken]),
        dsl::lang(RegexView::Concat(seq![RegexView::All, RegexView::Test(TestView::True),
            RegexView::Star(Box::new(RegexView::Test(TestView::True)))]), head, candidate, seq![set, kept]),
{
    junco_core::verify::dsl::lemma_last_state_change_lang(setter, stable, head, candidate, seq![]);
    junco_core::verify::dsl::lemma_last_state_change_lang(setter, stable, head, candidate, seq![set, kept]);
    assert(exists|i: int| 0 <= i < 2 && dsl::test_sem(setter, head, candidate, seq![set, kept][i])
        && forall|j: int| i < j < 2 ==> dsl::test_sem(stable, head, candidate, seq![set, kept][j])) by {
        assert(dsl::test_sem(setter, head, candidate, seq![set, kept][0]));
    }
    junco_core::verify::dsl::lemma_last_state_change_lang(setter, stable, head, candidate, seq![set, broken]);
    assert forall|i: int| 0 <= i < 2 implies
        !(dsl::test_sem(setter, head, candidate, seq![set, broken][i])
            && forall|j: int| i < j < 2 ==> dsl::test_sem(stable, head, candidate, seq![set, broken][j])) by {
        if i == 0 { assert(!dsl::test_sem(stable, head, candidate, seq![set, broken][1])); }
    }
    junco_core::verify::dsl::lemma_last_state_change_lang(TestView::True, TestView::True, head, candidate, seq![set, kept]);
    assert(exists|i: int| 0 <= i < 2 && dsl::test_sem(TestView::True, head, candidate, seq![set, kept][i])
        && forall|j: int| i < j < 2 ==> dsl::test_sem(TestView::True, head, candidate, seq![set, kept][j])) by {
        assert(dsl::test_sem(TestView::True, head, candidate, seq![set, kept][0]));
    }
}

fn shared_owner(source: Rule, candidate: &Record)
    -> (result: Result<Result<Option<bool>, HistoryError>, CompileError>)
    ensures result matches Ok(answer) ==> answer != Err(HistoryError::WrongHistoryOwner),
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let owner = share_store(&store);
    proof { books::lemma_same_store_owner_identity(store, owner); }
    let value = History::new(owner)?;
    let ghost original = source;
    let mut rule = CompiledRule::new(store, source)?;
    proof {
        history::lemma_empty_history(value, owner);
        compiled::lemma_constructed_decision(rule, original, store, value);
    }
    let ghost before = rule;
    let answer = rule.accepts_history(&value, candidate);
    proof { compiled::lemma_decision_result_facts(before, rule, value, *candidate, answer); }
    Ok(answer)
}

fn independent_owners(head: Head, candidate: &Record)
    -> (result: Result<Result<Option<bool>, HistoryError>, CompileError>)
    ensures result matches Ok(answer) ==> answer == Err(HistoryError::WrongHistoryOwner),
{
    let (mut left, right) = (Store::new(MAX_ARITY)?, Store::new(MAX_ARITY)?);
    proof { books::lemma_distinct_stores(&mut left, &right); }
    let left = Arc::new(left);
    let right = Arc::new(right);
    let same = CompiledRule::same_owner(&left, &right);
    proof { assert(!same); }
    let left_owner = share_store(&left);
    let left_history = History::new(left_owner)?;
    let checkpoint = left_history.checkpoint();
    let mut value = History::new(right)?;
    proof {
        history::lemma_empty_history(left_history, left_owner);
        history::lemma_empty_history(value, right);
        history::lemma_distinct_checkpoint_owner(left_history, value, checkpoint);
    }
    let ghost before_rollback = value;
    let rollback = value.rollback(checkpoint);
    proof {
        history::lemma_rollback_result(before_rollback, value, checkpoint, rollback);
        history::lemma_state_frame_facts(before_rollback, value);
        assert(rollback == Err(HistoryError::WrongCheckpointOwner));
    }
    let source = Rule::new(RuleMode::Require, head, RegexExpr::All);
    let ghost original = source;
    let mut rule = CompiledRule::new(left, source)?;
    proof {
        compiled::lemma_constructed_decision(rule, original, left, value);
    }
    let ghost before = rule;
    let answer = rule.accepts_history(&value, candidate);
    proof { compiled::lemma_decision_result_facts(before, rule, value, *candidate, answer); }
    Ok(answer)
}

// Exhaustive record tables are consumed after actual mutations, not supplied as premises.
fn record_truncate_table(value: &mut History, len: usize)
    -> (result: Result<(), HistoryError>)
    requires history::history_wf(*old(value)),
    ensures history::history_wf(*final(value)),
        if len >= history::raw_events(*old(value)).len() {
            result == Ok(()) && history::raw_events(*final(value)) == history::raw_events(*old(value))
                && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision()
                && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric())
        } else if old(value).spec_numeric().spec_revision() == u64::MAX {
            result == Err(HistoryError::RevisionExhausted)
                && history::raw_events(*final(value)) == history::raw_events(*old(value))
                && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision()
                && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric())
        } else {
            result == Ok(())
                && history::raw_events(*final(value)) == history::raw_events(*old(value)).take(len as int)
                && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric()).take(len as int)
                && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision() + 1
        },
{
    let ghost before = *value;
    let result = value.truncate(len);
    proof {
        history::lemma_truncate_result(before, *value, len, result);
        if len >= history::raw_events(before).len() || before.spec_numeric().spec_revision() == u64::MAX {
            history::lemma_state_frame_facts(before, *value);
        }
    }
    result
}

fn record_rollback_table(value: &mut History, checkpoint: history_store::history::Checkpoint)
    -> (result: Result<(), HistoryError>)
    requires history::history_wf(*old(value)),
    ensures history::history_wf(*final(value)),
        !history::checkpoint_owned(*old(value), checkpoint) ==>
            result == Err(HistoryError::WrongCheckpointOwner),
        history::checkpoint_owned(*old(value), checkpoint)
            && history::checkpoint_target(*old(value), checkpoint) < 0 ==>
                result == Err(HistoryError::CheckpointEvicted),
        history::checkpoint_owned(*old(value), checkpoint)
            && history::checkpoint_target(*old(value), checkpoint) > history::raw_events(*old(value)).len() ==>
                result == Err(HistoryError::CheckpointBeyondHistory),
        history::checkpoint_owned(*old(value), checkpoint)
            && history::checkpoint_target(*old(value), checkpoint) == history::raw_events(*old(value)).len() ==>
                result == Ok(())
                    && history::raw_events(*final(value)) == history::raw_events(*old(value))
                    && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric())
                    && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision(),
        history::checkpoint_owned(*old(value), checkpoint)
            && 0 <= history::checkpoint_target(*old(value), checkpoint) < history::raw_events(*old(value)).len() ==>
                if old(value).spec_numeric().spec_revision() == u64::MAX {
                    result == Err(HistoryError::RevisionExhausted)
                } else {
                    result == Ok(())
                        && history::raw_events(*final(value)) == history::raw_events(*old(value)).take(history::checkpoint_target(*old(value), checkpoint))
                        && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric()).take(history::checkpoint_target(*old(value), checkpoint))
                        && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision() + 1
                },
        result is Err ==> history::raw_events(*final(value)) == history::raw_events(*old(value))
            && history::stored_events(final(value).spec_numeric()) == history::stored_events(old(value).spec_numeric())
            && final(value).spec_numeric().spec_revision() == old(value).spec_numeric().spec_revision(),
{
    let ghost before = *value;
    let result = value.rollback(checkpoint);
    proof {
        history::lemma_rollback_result(before, *value, checkpoint, result);
        if result is Err || (history::checkpoint_owned(before, checkpoint)
            && history::checkpoint_target(before, checkpoint) == history::raw_events(before).len()) {
            history::lemma_state_frame_facts(before, *value);
        }
    }
    result
}

// These concrete reachable states cover no-op, shrink, owner precedence, and a future marker.
fn record_history_transactions(event: Record)
    -> (result: Result<History, HistoryError>)
    ensures result matches Ok(value) ==> history::same_rows(history::raw_events(value), seq![event])
        && value.spec_numeric().spec_revision() == 2,
{
    let mut events = Vec::new();
    events.push(event.clone());
    events.push(event.clone());
    let mut value = vec_history(events)?;
    let full = value.checkpoint();
    let ghost original = value;
    proof { history::lemma_checkpoint_matches(value, full); }
    let no_op = value.truncate(2);
    proof {
        history::lemma_truncate_result(original, value, 2, no_op);
        history::lemma_state_frame_facts(original, value);
        assert(no_op == Ok(()));
        history::lemma_checkpoint_owner_preserved(original, value, full);
    }
    let ghost before_shrink = value;
    let shrink = value.truncate(1);
    proof {
        history::lemma_truncate_result(before_shrink, value, 1, shrink);
        assert(shrink == Ok(()));
        history::lemma_checkpoint_owner_preserved(before_shrink, value, full);
    }
    let ghost before_beyond = value;
    let beyond = value.rollback(full);
    proof {
        history::lemma_rollback_result(before_beyond, value, full, beyond);
        history::lemma_state_frame_facts(before_beyond, value);
        assert(beyond == Err(HistoryError::CheckpointBeyondHistory));
    }
    let marker = value.checkpoint();
    let ghost before_fork = value;
    let mut fork = value.try_clone()?;
    proof { history::lemma_clone_facts(before_fork, fork, marker); }
    let ghost before_foreign = fork;
    let foreign = fork.rollback(marker);
    proof {
        history::lemma_rollback_result(before_foreign, fork, marker, foreign);
        history::lemma_state_frame_facts(before_foreign, fork);
        assert(foreign == Err(HistoryError::WrongCheckpointOwner));
    }
    let ghost before_noop = value;
    proof { history::lemma_checkpoint_matches(value, marker); }
    let no_op = value.rollback(marker);
    proof {
        history::lemma_rollback_result(before_noop, value, marker, no_op);
        history::lemma_state_frame_facts(before_noop, value);
        history::lemma_checkpoint_owner_preserved(before_noop, value, marker);
        assert(no_op == Ok(()));
    }
    let ghost before_push = value;
    let push = value.push(event);
    proof {
        history::lemma_push_result(before_push, value, event, push);
        history::lemma_checkpoint_owner_preserved(before_push, value, marker);
    }
    push?;
    let ghost before_rollback = value;
    let rollback = value.rollback(marker);
    proof {
        history::lemma_rollback_result(before_rollback, value, marker, rollback);
        assert(rollback == Ok(()));
    }
    Ok(value)
}

// The explicit numeric boundary is separate from the record lifecycle reachability invariant.
fn revision_exhaustion(events: Vec<history_store::store::Event>)
    requires events@.len() > 0,
{
    let mut stored = history::revision_boundary_record(17, events);
    let ghost before = stored;
    let exhausted = history::truncate_boundary_record(&mut stored, 0);
    proof { history::lemma_stored_truncate_result_facts(before, stored, 0, exhausted); }
    assert(exhausted == Err(HistoryError::RevisionExhausted));
    assert(history::stored_events(&stored) == events@);
    assert(stored.spec_revision() == u64::MAX);
    assert(stored@ == before@ && stored.spec_id() == 17);
    let count = stored.len();
    let ghost before_noop = stored;
    let unchanged = history::truncate_boundary_record(&mut stored, count);
    proof { history::lemma_stored_truncate_result_facts(before_noop, stored, count, unchanged); }
    assert(unchanged == Ok(()));
    assert(history::stored_events(&stored) == history::stored_events(&before));
    assert(stored.spec_revision() == u64::MAX);
    assert(stored@ == before@ && stored.spec_id() == 17);
    let ghost before_max_noop = stored;
    let max_noop = history::truncate_boundary_record(&mut stored, usize::MAX);
    proof { history::lemma_stored_truncate_result_facts(before_max_noop, stored, usize::MAX, max_noop); }
    assert(max_noop == Ok(()));
    assert(history::stored_events(&stored) == events@);
    assert(stored.spec_revision() == u64::MAX);
    assert(stored@ == before@ && stored.spec_id() == 17);
}

fn byte_identity<L: Limits>(path: &[u8], different: &[u8], limits: &mut L, world: &mut ObservationWorld)
    -> (result: Result<(u64, u64, u64), HistoryError>)
    requires path@ != different@,
    ensures result matches Ok((first, again, other)) ==> first == again && first != other,
{
    let owner = HistoryStore::new(1);
    let store = history_store::store::borrow_numeric_owner(&owner);
    let (first, first_receipt) = store.intern_observed(Component(0), path, limits, world)?;
    let (again, again_receipt) = store.intern_observed(Component(0), path, limits, world)?;
    let (other, other_receipt) = store.intern_observed(Component(0), different, limits, world)?;
    proof {
        records::lemma_byte_binding_pair_facts(store, 0, path@, first, first_receipt@,
            path@, again, again_receipt@);
        records::lemma_byte_binding_pair_facts(store, 0, path@, first, first_receipt@,
            different@, other, other_receipt@);
        history_store::store::lemma_byte_binding_reuse(first_receipt.borrow(), again_receipt.borrow());
        history_store::store::lemma_byte_binding_separation(first_receipt.borrow(), other_receipt.borrow());
    }
    Ok((first, again, other))
}

// Releasing the first guard permits arbitrary intervening writers; only lifecycle facts survive.
fn retained_raw_observations<L: Limits>(arity: usize, events: &[history_store::store::Event],
    limits: &mut L, world: &mut ObservationWorld) -> (result: Result<(), HistoryError>)
    requires 1 <= arity <= MAX_ARITY,
{
    let owner = HistoryStore::new(arity);
    let store = history_store::store::borrow_numeric_owner(&owner);
    let handle = owner.new_history(limits, world)?;
    let record = store.history_record(&handle)?;
    let tracked previous;
    {
        let guard = record.read();
        let observed = guard.as_slice();
        let len = guard.len();
        let revision = guard.revision();
        proof {
            guard.lemma_observation();
            assert(records::events_view(observed@) == guard.snapshot_view().value().events);
            assert(len == guard.snapshot_view().value().events.len());
            assert(revision == guard.snapshot_view().value().revision);
            previous = guard.snapshot();
        }
    }
    let append = store.append(&handle, events, limits, world);
    proof {
        records::lemma_append_result_facts(store, handle, events@, append);
        if events@.len() > 0 && append is Ok {
            records::lemma_record_append_observed(handle, events@, append);
            assert(exists|before: history_store::history::StoredHistory, after: history_store::history::StoredHistory|
                records::record_transaction(handle, before, after)
                    && history::stored_events(&after) == history::stored_events(&before) + events@
                    && after.spec_revision() == before.spec_revision());
        }
    }
    let _ = append;
    let truncate = store.truncate(&handle, 1);
    proof {
        records::lemma_truncate_result_facts(store, handle, 1, truncate);
        records::lemma_record_truncate_observed(handle, 1, truncate);
    }
    let later = record.read();
    later.validate_snapshot(Tracked(&previous));
    assert(previous.value().revision <= later.snapshot_view().value().revision);
    assert(previous.value().revision == later.snapshot_view().value().revision ==>
        previous.value().events.is_prefix_of(later.snapshot_view().value().events));
    Ok(())
}
}

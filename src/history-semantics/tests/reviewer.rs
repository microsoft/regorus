//! Reviewer theorems for the ordered record monitor, using only public contracts.
#![cfg(all(verus_keep_ghost, feature = "runtime"))]

extern crate alloc;

use alloc::sync::Arc;
use history_semantics::spec::monitor::{
    ValidatorView, check_frame, check_step, check_total, input_valid, permits_result,
    rollback_step, trace_safe,
};
use history_semantics::validator::verify::{
    lemma_check_preserves_trace_safe, lemma_rollback_preserves_trace_safe,
};
use history_semantics::validator::{Decision, Validator};
use history_store::record::{
    Store,
    verify::{Transaction, encode_result},
};
use history_syntax::spec::records::*;
use history_syntax::{Head, MAX_ARITY, Pattern, Record, RegexExpr, Rule, RuleMode, Value};
use junco_core::event::Request;
use junco_core::spec::questions::{DomainsView, in_domains, refines};
use junco_core::spec::semantics::{
    head_matches, history_view, input_error, least_violation, policy_denies, policy_permits,
    resource_error, rule_violated,
};
use junco_core::{CompileError, HistoryError};
use vstd::prelude::*;

verus! {

broadcast use vstd::seq::group_seq_lemmas;

// ----- thm:matcher at the monitor level -----

/// The three readable cases of `check_step`: a grant means no rule is violated; a denial
/// names the first violated rule, in source order, by index and mode; errors are operational
/// resource failures or the encoder's exact input conflict. Spelled out with `rule_violated` without further unfolding.
pub open spec fn stmt_monitor_check<M>(
    before: ValidatorView, tx: Transaction, request: Request<M>, result: Result<Decision<M>, HistoryError>,
) -> bool {
    match result {
        Ok(Decision::Grant(grant)) => grant.event == request.event
            && forall|i: int| 0 <= i < before.rules.len()
                ==> !rule_violated(#[trigger] before.rules[i], request.event, before.history),
        Ok(Decision::Denied(denial)) => denial.event == request.event && exists|i: int|
            0 <= i < before.rules.len()
            && rule_violated(#[trigger] before.rules[i], request.event, before.history)
            && denial.mode == before.rules[i].mode
            && i == denial.index as int
            && forall|j: int| 0 <= j < i ==> !rule_violated(#[trigger] before.rules[j], request.event, before.history),
        Err(e) => resource_error(e) || (input_error(e) && encode_result(tx, request.event, Err(e))),
    }
}

/// `thm:matcher` for `Validator::check`: the contract's `check_step` and `check_frame` give the
/// readable statement.
pub proof fn theorem_monitor_check<M>(
    before: ValidatorView, after: ValidatorView, tx: Transaction, request: Request<M>,
    result: Result<Decision<M>, HistoryError>,
)
    requires check_frame(before, after, request, result), check_step(before, tx, request, result),
    ensures stmt_monitor_check(before, tx, request, result),
{
    match result {
        Ok(Decision::Grant(_)) => {
            assert forall|i: int| 0 <= i < before.rules.len()
                implies !rule_violated(#[trigger] before.rules[i], request.event, before.history) by {
                if rule_violated(before.rules[i], request.event, before.history) {
                    assert(policy_denies(before.rules, request.event, before.history));
                }
            }
        },
        Ok(Decision::Denied(denial)) => {
            let i = denial.index as int;
            assert(rule_violated(before.rules[i], request.event, before.history));
        },
        Err(_) => {},
    }
}

/// Valid inputs cannot produce input errors, even when both entry points have to race other
/// users of the store. Each call checks validity at its own actual acquisition.
pub proof fn theorem_monitor_resource_errors<M>(before: ValidatorView, checked_tx: Transaction,
    permitted_tx: Transaction, request: Request<M>, checked: Result<Decision<M>, HistoryError>,
    permitted: Result<bool, HistoryError>)
    requires check_step(before, checked_tx, request, checked), check_total(before, checked_tx, request, checked),
        permits_result(before, permitted_tx, request.event, permitted),
        input_valid(checked_tx, request.event), input_valid(permitted_tx, request.event),
    ensures checked matches Err(e) ==> resource_error(e), permitted matches Err(e) ==> resource_error(e),
        !(checked matches Err(HistoryError::UnknownId { .. })), !(permitted matches Err(HistoryError::UnknownId { .. })),
{}

/// A rejection names the conflicting field in the acquired store and the actual candidate.
/// When several faults coexist, this does not assert that a later conflicting field was visited.
pub proof fn theorem_monitor_checked_conflicts<M>(before: ValidatorView, tx: Transaction,
    request: Request<M>, error: HistoryError)
    requires check_step(before, tx, request, Err(error)), input_error(error),
    ensures encode_result(tx, request.event, Err(error)), match error {
        HistoryError::FieldType { field, expected, found } => {
            let g = junco_core::compile::registry_ty(tx.before.fields);
            let t = record_ty(request.event@);
            g.contains_key(field@) && t.contains_key(field@) && g[field@] == expected && t[field@] == found && expected != found
        },
        HistoryError::FieldCapacity { field,capacity } => capacity == tx.before.book.len() && request.event@.contains_key(field@)
            && (junco_core::compile::registry_names(tx.before.fields) + request.event@.dom()).len() > capacity,
        HistoryError::DuplicateField { field } => request.event@.contains_key(field@) && !record_wf(request.event),
        _ => false,
    },
{}

/// First-use tags include prior additions by other store users; structural correctness alone
/// cannot exclude a capacity or type conflict at registration.
fn valid_rule_registration(builder: &mut history_semantics::validator::ValidatorBuilder, rule: Rule)
    -> (result: Result<(), CompileError>)
    requires old(builder).wf(), junco_core::spec::semantics::rule_wf(rule@),
    ensures if let Err(e) = result {
        let tx = final(builder).transaction();
        let fields = tx.before.fields;
        let valid = compatible(junco_core::compile::registry_ty(fields),junco_core::spec::semantics::rule_ty(rule@))
            && (junco_core::compile::registry_names(fields) + junco_core::spec::semantics::rule_fields(rule@)).len() <= tx.before.book.len();
        valid ==> (e matches CompileError::Runtime(h) && resource_error(h))
    } else { true },
{ builder.add_rule(rule)?; Ok(()) }

/// `permits` answers exactly whether every rule accepts the candidate after the committed history.
pub proof fn theorem_monitor_permits(
    v: ValidatorView, tx: Transaction, candidate: Record, result: Result<bool, HistoryError>,
)
    requires permits_result(v, tx, candidate, result),
    ensures result matches Ok(permitted) ==> permitted == forall|i: int| 0 <= i < v.rules.len()
        ==> !rule_violated(#[trigger] v.rules[i], candidate, v.history),
{
    if let Ok(permitted) = result {
        if permitted {
            assert forall|i: int| 0 <= i < v.rules.len()
                implies !rule_violated(#[trigger] v.rules[i], candidate, v.history) by {
                if rule_violated(v.rules[i], candidate, v.history) {
                    assert(policy_denies(v.rules, candidate, v.history));
                }
            }
        }
    }
}

// ----- trace safety before the first eviction -----

/// One observable step of a `Validator`: a `check` with its result, or a `rollback` with its result.
pub enum Step<M> {
    Check(Transaction, Request<M>, Result<Decision<M>, HistoryError>),
    Rollback(Result<(), HistoryError>),
}

/// What the public `check` and `rollback` contracts guarantee about one step.
pub open spec fn step_ok<M>(before: ValidatorView, after: ValidatorView, step: Step<M>) -> bool {
    match step {
        Step::Check(tx, request, result) => check_frame(before, after, request, result)
            && check_step(before, tx, request, result),
        Step::Rollback(result) => rollback_step(before, after, result),
    }
}

/// A run: `states[0]` is a freshly finished validator (empty history) and every step is one
/// `check` or `rollback`.
pub open spec fn run_ok<M>(states: Seq<ValidatorView>, steps: Seq<Step<M>>) -> bool {
    &&& states.len() == steps.len() + 1
    &&& states[0].history == Seq::<Record>::empty() && states[0].evicted == 0
    &&& forall|k: int| 0 <= k < steps.len() ==> step_ok(states[k], states[k + 1], #[trigger] steps[k])
}

/// Until the first eviction, each committed event was permitted against its preceding
/// prefix. On an unlimited store the conclusion holds for the entire run.
pub proof fn theorem_trace_safe<M>(states: Seq<ValidatorView>, steps: Seq<Step<M>>, k: int)
    requires run_ok(states, steps), 0 <= k < states.len(),
    ensures (states[k].evicted == 0 || states[k].mlimit is None) ==> trace_safe(states[k]),
    decreases k,
{
    if k == 0 {
        assert(states[0].history.len() == 0);
    } else if states[k].evicted == 0 || states[k].mlimit is None {
        assert(step_ok(states[k - 1], states[k], steps[k - 1]));
        theorem_trace_safe(states, steps, k - 1);
        match steps[k - 1] {
            Step::Check(tx, request, result) => lemma_check_preserves_trace_safe(states[k - 1], states[k], tx, request, result),
            Step::Rollback(result) => lemma_rollback_preserves_trace_safe(states[k - 1], states[k], result),
        }
    }
}

// ----- analyzer-to-monitor bridge on declared domains, stated with `refines` -----

/// If `p` refines `q` on the declared domains (`at_least_as_strict(p, q)` returned `Holds`),
/// then whenever a validator over `p` grants a request inside the domains, the validator over `q`
/// with the same history permits it, so it cannot deny it.
pub proof fn theorem_analyzer_to_monitor<M>(
    domains: DomainsView, p: ValidatorView, q: ValidatorView, p_tx: Transaction, q_tx: Transaction,
    request: Request<M>, result_p: Result<Decision<M>, HistoryError>,
    result_q: Result<Decision<M>, HistoryError>,
)
    requires
        refines(domains, p.rules, q.rules),
        q.history == p.history,
        in_domains(domains, request.event@, history_view(p.history)),
        check_step(p, p_tx, request, result_p), check_step(q, q_tx, request, result_q),
        result_p is Ok && result_p->Ok_0 is Grant,
    ensures
        policy_permits(q.rules, request.event, q.history),
        !(result_q matches Ok(Decision::Denied(_))),
{
    junco_core::spec::questions::lemma_concrete_denial(p.rules, request.event, p.history);
    junco_core::spec::questions::lemma_concrete_denial(q.rules, request.event, q.history);
    assert(policy_permits(p.rules, request.event, p.history));
    if let Ok(Decision::Denied(denial)) = result_q {
        let i = choose|i: int| #[trigger] least_violation(q.rules, request.event, q.history, i)
            && denial.mode == q.rules[i].mode;
        assert(policy_denies(q.rules, request.event, q.history));
    }
}

// ----- executable clients over the record interface -----

/// Exec client: builds a validator with one rule over `head` and checks one request; the result
/// satisfies `thm:matcher` and the state is trace safe, discharged from the public contracts only.
fn monitor_client<M>(head: Head, request: Request<M>)
    -> (result: Result<(Validator, Result<Decision<M>, HistoryError>), CompileError>)
    ensures result matches Ok((state, answer)) ==> {
        let before = ValidatorView { history: Seq::<Record>::empty(), ..state@ };
        &&& state.wf()
        &&& state@.rules == seq![Rule { mode: RuleMode::Forbid, head, tail: RegexExpr::All }@]
        &&& junco_core::spec::semantics::rule_wf(state@.rules[0])
        &&& check_frame(before, state@, request, answer)
        &&& stmt_monitor_check(before, state.transaction(), request, answer)
        &&& trace_safe(state@)
        &&& head_matches(head@, request.event@) ==> !(answer matches Ok(Decision::Grant(_)))
    },
{
    let store = Arc::new(Store::new(MAX_ARITY)?);
    let mut builder = Validator::builder(store);
    let rule = Rule::new(RuleMode::Forbid, head, RegexExpr::All);
    let ghost source = rule;
    builder.add_rule(rule)?;
    proof { assert(builder.rules() =~= seq![source@]); }
    let mut state = builder.finish()?;
    let ghost before = state@;
    let answer = state.check(request);
    proof {
        theorem_monitor_check(before, state@, state.transaction(), request, answer);
        assert(trace_safe(before));
        lemma_check_preserves_trace_safe(before, state@, state.transaction(), request, answer);
        if head_matches(head@, request.event@) {
            assert(rule_violated(before.rules[0], request.event, before.history));
        }
    }
    Ok((state, answer))
}

/// A concrete two-field record needs no projection, hashing, or event-law hypothesis.
fn monitor_client_two_fields<M>(principal: i64, size: i64, metadata: M)
    -> (result: Result<(Validator, Result<Decision<M>, HistoryError>), CompileError>)
    ensures result matches Ok((state, answer)) ==> state.wf() && trace_safe(state@)
        && (answer matches Ok(Decision::Grant(g)) ==> g.metadata == metadata),
{
    let event = Record::new([("principal",Value::int(principal)), ("size",Value::int(size))]);
    let head = Head::new([("principal",Pattern::variable("p")), ("size",Pattern::variable("s"))]);
    monitor_client(head, Request::new(event, metadata))
}

} // verus!

#[test]
fn compiles() {}

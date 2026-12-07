//! Ordered decisions over source rules and committed records. The registry retained by a
//! validator may lag other users of its store; input errors refer to the encoding transaction.

use crate::validator::Decision;
use history_store::record::verify::{Transaction, encode_result};
use history_store::store::Event as NumericEvent;
use history_syntax::Record;
use history_syntax::spec::records::*;
use junco_core::HistoryError;
use junco_core::compile::{registry_names, registry_ty};
use junco_core::event::Request;
use junco_core::spec::semantics::{input_error, least_violation, policy_permits, resource_error};
use vstd::prelude::*;

verus! {

/// Rules are in registration order; history is oldest first. Types and names are the last
/// publication observed by this validator, not a pure view of a shared mutex.
pub struct ValidatorView {
    pub rules: Seq<RuleView>,
    pub history: Seq<Record>,
    /// Number of oldest committed records removed by memory pressure.
    pub evicted: nat,
    pub mlimit: Option<usize>,
    pub store_ty: TyMap,
    pub store_fields: Set<FieldView>,
    pub capacity: nat,
}

pub open spec fn typed_frame(before: ValidatorView, after: ValidatorView) -> bool {
    ty_le(before.store_ty, after.store_ty) && before.store_fields.subset_of(after.store_fields)
        && after.capacity == before.capacity
}

/// Conflict checks and their converse are against the state acquired under the lock.
pub open spec fn input_valid(tx: Transaction, q: Record) -> bool {
    record_wf(q) && compatible(registry_ty(tx.before.fields), record_ty(q@))
        && (registry_names(tx.before.fields) + q@.dom()).len() <= tx.before.book.len()
}

/// A checked input error is the encoder's exact error (field, tags, and committed prefix).
/// Resource failures may instead interrupt evaluation or prevent the append.
pub open spec fn input_outcome<T>(tx: Transaction, q: Record, result: Result<T, HistoryError>) -> bool {
    match result {
        Ok(_) => exists|n: NumericEvent| #[trigger] encode_result(tx, q, Ok(n)),
        Err(e) => encode_result(tx, q, Err(e)) || (resource_error(e)
            && exists|n: NumericEvent| #[trigger] encode_result(tx, q, Ok(n))),
    }
}

/// A grant may remove oldest rows before appending, but only on a memory-limited store.
pub open spec fn retained(before: ValidatorView, after: ValidatorView) -> bool {
    let k = after.evicted - before.evicted;
    &&& 0 <= k <= before.history.len()
    &&& (before.mlimit is None ==> k == 0)
    &&& after.history.len() == before.history.len() - k + 1
    &&& after.history.drop_last() == before.history.skip(k)
}

pub open spec fn check_frame<M>(before: ValidatorView, after: ValidatorView, request: Request<M>,
    result: Result<Decision<M>, HistoryError>) -> bool {
    after.rules == before.rules && after.mlimit == before.mlimit && match result {
        Ok(Decision::Grant(grant)) => grant.event == request.event && grant.metadata == request.metadata
            && retained(before, after) && after.history.last().field_seq() == request.event.field_seq(),
        Ok(Decision::Denied(denial)) => denial.event == request.event && after.history == before.history && after.evicted == before.evicted,
        Err(_) => after.history == before.history && after.evicted == before.evicted,
    }
}

pub open spec fn check_step<M>(before: ValidatorView, tx: Transaction, request: Request<M>,
    result: Result<Decision<M>, HistoryError>) -> bool {
    input_outcome(tx, request.event, result) && match result {
        Ok(Decision::Grant(_)) => record_wf(request.event) && policy_permits(before.rules, request.event, before.history),
        Ok(Decision::Denied(d)) => record_wf(request.event)
            && least_violation(before.rules, request.event, before.history, d.index as int)
            && d.mode == before.rules[d.index as int].mode,
        Err(e) => resource_error(e) || input_error(e),
    }
}

pub open spec fn check_total<M>(before: ValidatorView, tx: Transaction, request: Request<M>,
    result: Result<Decision<M>, HistoryError>) -> bool {
    input_valid(tx, request.event) ==> !(result matches Err(e) && input_error(e))
}

pub open spec fn permits_result(before: ValidatorView, tx: Transaction, candidate: Record,
    result: Result<bool, HistoryError>) -> bool {
    input_outcome(tx, candidate, result) && match result {
        Ok(permitted) => record_wf(candidate) && permitted == policy_permits(before.rules, candidate, before.history),
        Err(e) => resource_error(e) || (input_error(e) && !input_valid(tx, candidate)),
    }
}

pub open spec fn rollback_step(before: ValidatorView, after: ValidatorView, result: Result<(), HistoryError>) -> bool {
    after.rules == before.rules && after.store_ty == before.store_ty && after.store_fields == before.store_fields
        && after.capacity == before.capacity && after.mlimit == before.mlimit && after.evicted == before.evicted && match result {
            Ok(()) => after.history.is_prefix_of(before.history), Err(_) => after.history == before.history,
        }
}

pub open spec fn trace_safe(v: ValidatorView) -> bool {
    forall|j: int| 0 <= j < v.history.len()
        ==> policy_permits(v.rules, #[trigger] v.history[j], v.history.take(j))
}

} // verus!

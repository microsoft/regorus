//! Ordered authorization and append-on-grant request handling.

use crate::compiled_rule::CompiledRule;
#[cfg(verus_keep_ghost)]
use crate::{compiled_rule::verify as compiled, spec::monitor::*};
use alloc::{borrow::ToOwned, string::String, sync::Arc, vec::Vec};
#[cfg(verus_keep_ghost)]
use history_store::history::verify as raw;
use history_store::history::{Checkpoint, History, PreparedRecord};
use history_store::record::{Store, verify as books};
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::*;
use history_syntax::{Record, Rule, RuleMode};
use junco_core::errors::{CompileError, HistoryError};
use junco_core::event::{Grant, Request};
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
#[cfg(verus_keep_ghost)]
use junco_core::{
    compile::*,
    spec::semantics as sem,
    verify::history_specs::{no_invariant_compile_failure, no_invariant_failure},
};
use vstd::prelude::*;

/// Diagnostic returned when the first matching rule is violated.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Denial {
    /// Zero-based source-order index of the first violated rule.
    pub index: usize,
    /// Whether the violated rule required or forbade its tail language.
    pub mode: RuleMode,
    /// Candidate event that was denied and was not appended to history.
    pub event: Record,
    /// Human-readable explanation of the failed history relation.
    pub message: String,
}

/// Result of checking one capability request.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision<M> {
    /// Request was accepted and appended to committed history.
    Grant(Grant<M>),
    /// Request was rejected atomically; committed history is unchanged.
    Denied(Denial),
}

#[verus_verify]
impl<M> Decision<M> {
    /// Returns `true` exactly for [`Decision::Grant`].
    #[verus_spec(result => ensures result == (self is Grant))]
    pub fn is_grant(&self) -> bool {
        matches!(self, Self::Grant(_))
    }
}

/// Compiles ordered rules against one store's permanent field registry.
#[verus_verify]
pub struct ValidatorBuilder {
    pub(crate) store: Arc<Store>,
    pub(crate) rules: Vec<CompiledRule>,
    pub(crate) tx: Ghost<books::Transaction>,
}

/// Stateful validator for a fixed ordered rule set.
#[verus_verify]
pub struct Validator {
    pub(crate) rules: Vec<CompiledRule>,
    pub(crate) history: History,
    pub(crate) tx: Ghost<books::Transaction>,
}

verus! {
impl ValidatorBuilder {
    pub closed spec fn wf(&self) -> bool { verify::table_at(self.rules@, self.store, self.tx@.after) }
    pub closed spec fn rules(&self) -> Seq<RuleView> { sem::rule_views(compiled::compiled_sources(self.rules@)) }
    pub closed spec fn transaction(&self) -> books::Transaction { self.tx@ }
    pub closed spec fn registry_store(&self) -> Arc<Store> { self.store }

    /// Creates an empty builder. Other owners may register more fields before its first rule.
    pub fn new(store: Arc<Store>) -> (builder: Self)
        requires books::store_wf(*store),
        ensures builder.wf(), builder.rules() == Seq::<RuleView>::empty(), builder.registry_store() == store,
    {
        let ghost empty = books::empty_snapshot(store.capacity_spec());
        proof { books::lemma_empty_snapshot(&*store); }
        let builder = Self { store, rules: Vec::new(), tx: Ghost(books::Transaction { before: empty, after: empty }) };
        assert(builder.rules() =~= Seq::<RuleView>::empty());
        builder
    }

    /// Compiles and appends a source rule, retaining partial registry growth even on error.
    pub fn add_rule(&mut self, source: Rule) -> (result: Result<&mut Self, CompileError>)
        requires old(self).wf(),
        ensures no_invariant_compile_failure(result), match result {
            Err(e) => final(self).wf() && final(self).rules() == old(self).rules()
                && final(self).registry_store() == old(self).registry_store()
                && ((e == CompileError::Runtime(HistoryError::AllocationFailed) && final(self).transaction() == old(self).transaction())
                    || (books::transaction_frame(&*old(self).registry_store(), old(self).transaction().after,
                        old(self).transaction().after, final(self).transaction())
                        && junco_core::verify::flatten::compile_error(e, source@, final(self).transaction().before.fields,
                            old(self).registry_store().capacity_spec()))),
            Ok(borrow) => { let b = mut_ref_current(borrow);
                &&& b.wf() && b.registry_store() == old(self).registry_store() && b.rules() == old(self).rules().push(source@)
                &&& sem::rule_wf(source@) && ty_le(sem::rule_ty(source@), registry_ty(b.transaction().after.fields))
                &&& books::transaction_frame(&*old(self).registry_store(), old(self).transaction().after,
                    old(self).transaction().after, b.transaction())
                &&& mut_ref_future(borrow) == *final(self)
            },
        },
    {
        let ghost before = *self;
        let mut world = ObservationWorld;
        if world.try_reserve_vec(&mut self.rules, 1).is_err() {
            source.dispose();
            return Err(HistoryError::AllocationFailed.into());
        }
        let mut limits = self.store.limiter();
        let (rule, tx) = CompiledRule::new_observed(
            self.store.clone(), source, &mut limits, &mut world, Ghost(self.tx@.after),
        );
        self.tx = tx;
        proof { verify::lift_table(before.rules@, self.store, before.tx@.after, tx@.after); }
        let rule = rule?;
        self.rules.push(rule);
        proof {
            assert(compiled::compiled_sources(self.rules@) =~= compiled::compiled_sources(before.rules@).push(source));
            assert(self.rules() =~= before.rules().push(source@));
            assert forall|i: int| 0 <= i < self.rules@.len() implies
                verify::rule_at(#[trigger] self.rules@[i], self.store, tx@.after) by {
                if i < before.rules@.len() { assert(self.rules@[i] == before.rules@[i]); }
            }
        }
        Ok(self)
    }

    /// Starts with the empty committed history in the rules' own store.
    pub fn finish(self) -> (result: Result<Validator, HistoryError>)
        requires self.wf(),
        ensures no_invariant_failure(result), result matches Err(e) ==> sem::resource_error(e),
            result matches Ok(v) ==> v.wf() && v@.rules == self.rules() && v@.history == Seq::<Record>::empty()
                && v@.evicted == 0 && v@.mlimit == self.registry_store().config().mlimit
                && v.transaction() == self.transaction(),
    {
        let history = History::new(self.store)?;
        proof { raw::lemma_empty_history(history, self.store); }
        Ok(Validator { rules: self.rules, history, tx: self.tx })
    }
}

#[cfg(verus_keep_ghost)]
impl View for Validator {
    type V = ValidatorView;
    closed spec fn view(&self) -> ValidatorView {
        ValidatorView { rules: sem::rule_views(compiled::compiled_sources(self.rules@)), history: raw::raw_events(self.history),
            evicted: raw::evicted(self.history), mlimit: raw::store_of(self.history).config().mlimit,
            store_ty: registry_ty(self.tx@.after.fields), store_fields: registry_names(self.tx@.after.fields),
            capacity: raw::store_of(self.history).capacity_spec() }
    }
}

impl Validator {
    pub closed spec fn transaction(&self) -> books::Transaction { self.tx@ }
    pub closed spec fn wf(&self) -> bool {
        raw::history_wf(self.history) && verify::table_at(self.rules@, raw::store_of(self.history), self.tx@.after)
            && verify::rows_typed(self@.history, self@.store_ty)
    }

    pub fn builder(store: Arc<Store>) -> (result: ValidatorBuilder)
        requires books::store_wf(*store),
        ensures result.wf(), result.rules() == Seq::<RuleView>::empty(), result.registry_store() == store,
    { ValidatorBuilder::new(store) }

    /// Authorizes against the retained history before any eviction. Only a grant can evict
    /// old records and append the request; it returns the caller's metadata untouched.
    pub fn check<M>(&mut self, request: Request<M>) -> (result: Result<Decision<M>, HistoryError>)
        requires old(self).wf(),
        ensures final(self).wf(), verify::acquisition(*old(self), *final(self)), typed_frame(old(self)@, final(self)@),
            check_frame(old(self)@, final(self)@, request, result), check_step(old(self)@, final(self).transaction(), request, result),
            check_total(old(self)@, final(self).transaction(), request, result),
            result matches Ok(Decision::Denied(d)) ==> verify::denial_message(d),
            raw::owner_frame(verify::validator_history(*old(self)), verify::validator_history(*final(self))),
    {
        let mut limits = self.history.store().limiter();
        self.check_with(request, &mut limits, &mut ObservationWorld)
    }

    fn check_with<M, L: Limits>(&mut self, request: Request<M>, limits: &mut L, world: &mut ObservationWorld)
        -> (result: Result<Decision<M>, HistoryError>)
        requires old(self).wf(),
        ensures final(self).wf(), verify::acquisition(*old(self), *final(self)), typed_frame(old(self)@, final(self)@),
            check_frame(old(self)@, final(self)@, request, result), check_step(old(self)@, final(self).transaction(), request, result),
            check_total(old(self)@, final(self).transaction(), request, result),
            result matches Ok(Decision::Denied(d)) ==> verify::denial_message(d),
            raw::owner_frame(verify::validator_history(*old(self)), verify::validator_history(*final(self))),
    {
        let ghost entry = *self;
        proof { raw::lemma_history_frame_facts(entry.history, entry.history); }
        let (prepared, first) = self.inspect(&request.event, limits, world)?;
        if let Some(index) = first {
            let mode = self.rules[index].mode();
            proof { compiled::lemma_compiled_source_mode(self.rules@[index as int], mode); }
            let message = match mode {
                RuleMode::Require => "committed history does not satisfy required past-regex rule".to_owned(),
                RuleMode::Forbid => "committed history satisfies forbidden past-regex rule".to_owned(),
            };
            return Ok(Decision::Denied(Denial { index, mode, event: request.event, message }));
        }
        let result = self.history.push_prepared(prepared, limits, world);
        proof {
            raw::lemma_history_frame_facts(entry.history, self.history);
            let h = raw::raw_events(self.history);
            if result is Ok {
                let k = raw::evicted(self.history) - raw::evicted(entry.history);
                assert forall|j: int| 0 <= j < h.len() implies ty_le(record_ty((#[trigger] h[j])@), self@.store_ty) by {
                    if j < h.len()-1 {
                        assert(h.drop_last()[j] == entry@.history.skip(k)[j]);
                        assert(h[j] == entry@.history[j + k]);
                    } else { assert(h[j].field_seq() == request.event.field_seq()); }
                }
            }
        }
        result?;
        Ok(Decision::Grant(Grant { event: request.event, metadata: request.metadata }))
    }

    /// Evaluates without appending. Registration of candidate fields is permanent even on denial.
    pub fn permits(&mut self, candidate: &Record) -> (result: Result<bool, HistoryError>)
        requires old(self).wf(),
        ensures final(self).wf(), verify::acquisition(*old(self), *final(self)), typed_frame(old(self)@, final(self)@),
            final(self)@.rules == old(self)@.rules, final(self)@.history == old(self)@.history,
            final(self)@.evicted == old(self)@.evicted, final(self)@.mlimit == old(self)@.mlimit,
            permits_result(old(self)@, final(self).transaction(), *candidate, result), no_invariant_failure(result),
            raw::owner_frame(verify::validator_history(*old(self)), verify::validator_history(*final(self))),
    {
        let ghost entry = *self;
        proof { raw::lemma_history_frame_facts(entry.history, entry.history); }
        let mut limits = self.history.store().limiter();
        let (_, first) = self.inspect(candidate, &mut limits, &mut ObservationWorld)?;
        proof { if let Some(index) = first {
            assert(sem::rule_violated(entry@.rules[index as int], *candidate, entry@.history));
            assert(sem::policy_denies(entry@.rules, *candidate, entry@.history));
        } }
        Ok(first.is_none())
    }

    /// Encode even for an empty table or a head mismatch; scans and append reuse this receipt.
    fn inspect<'a, L: Limits>(&mut self, candidate: &'a Record, limits: &mut L, world: &mut ObservationWorld)
        -> (result: Result<(PreparedRecord<'a>, Option<usize>), HistoryError>)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).history == old(self).history, final(self)@.rules == old(self)@.rules,
            verify::acquisition(*old(self), *final(self)), typed_frame(old(self)@, final(self)@),
            input_outcome(final(self).transaction(), *candidate, result),
            match result {
                Err(e) => sem::resource_error(e) || (sem::input_error(e) && !input_valid(final(self).transaction(), *candidate)),
                Ok((p, index)) => p.record_model() == *candidate && p.transaction() == final(self).transaction()
                    && p.owner() == books::store_id(*raw::store_of(old(self).history))
                    && books::encode_result(p.transaction(), *candidate, Ok(p.numeric_model()))
                    && match index {
                        Some(i) => i < final(self).rules@.len() && sem::least_violation(old(self)@.rules, *candidate, old(self)@.history, i as int),
                        None => sem::policy_permits(old(self)@.rules, *candidate, old(self)@.history),
                    },
            },
    {
        let ghost entry = *self;
        proof { raw::lemma_history_wf(self.history); raw::lemma_history_frame_facts(self.history, self.history); }
        let (prepared, tx) = self.history.prepare_observed(candidate, limits, world, Ghost(self.tx@.after));
        self.tx = tx;
        proof {
            let cap = self@.capacity;
            verify::lift_table(self.rules@, raw::store_of(self.history), entry.tx@.after, tx@.after);
            lemma_registry_monotone(entry.tx@.after.fields, tx@.after.fields, cap);
            assert(verify::rows_typed(self@.history, self@.store_ty));
        }
        let prepared = prepared?;
        let numeric = prepared.numeric();
        assert(books::encode_result(tx@, *candidate, Ok(numeric)));
        assert(exists|n| #[trigger] books::encode_result(tx@, *candidate, Ok(n)));
        let mut i = 0;
        while i < self.rules.len()
            invariant i <= self.rules@.len(), entry == *old(self), self.wf(), self.tx@ == tx@,
                self@.rules == entry@.rules, self.history == entry.history, verify::acquisition(entry,*self),
                typed_frame(entry@, self@),
                books::encode_result(tx@, *candidate, Ok(numeric)), numeric == prepared.numeric_model(),
                prepared.record_model() == *candidate, prepared.transaction() == tx@,
                prepared.owner() == books::store_id(*raw::store_of(entry.history)),
                forall|j: int| 0 <= j < i ==> !sem::rule_violated(#[trigger] entry@.rules[j], *candidate, entry@.history),
            decreases self.rules@.len() - i,
        {
            let ghost prior = *self;
            let rule = &mut self.rules[i];
            let answer = rule.accepts_encoded_with_limits(&self.history, candidate, &numeric, Ghost(tx@.after), limits, world);
            let mode = rule.mode();
            proof {
                compiled::lemma_dsl_violation(*rule, self.history, *candidate, answer, mode);
                assert forall|j: int| 0 <= j < self.rules@.len() implies
                    verify::rule_at(#[trigger] self.rules@[j], raw::store_of(self.history), tx@.after) by {
                    if j != i { assert(self.rules@[j] == prior.rules@[j]); }
                }
                assert(self@.rules =~= prior@.rules);
                assert(exists|n| #[trigger] books::encode_result(tx@, *candidate, Ok(n)));
            }
            let violated = match answer? {
                None => false,
                Some(inside) => match mode { RuleMode::Require => !inside, RuleMode::Forbid => inside },
            };
            if violated { return Ok((prepared, Some(i))); }
            i += 1;
        }
        Ok((prepared, None))
    }

    /// Retained committed grants, oldest first.
    pub fn history(&self) -> (result: &[Record]) ensures result@ == self@.history,
    { self.history.as_slice() }

    pub fn checkpoint(&self) -> (result: Checkpoint) ensures raw::checkpoint_matches(verify::validator_history(*self), result),
    { self.history.checkpoint() }

    pub fn rollback(&mut self, checkpoint: Checkpoint) -> (result: Result<(), HistoryError>)
        requires old(self).wf(),
        ensures final(self).wf(), rollback_step(old(self)@, final(self)@, result), final(self).transaction() == old(self).transaction(),
            raw::owner_frame(verify::validator_history(*old(self)), verify::validator_history(*final(self))),
            raw::rollback_result(verify::validator_history(*old(self)), verify::validator_history(*final(self)), checkpoint, result),
    {
        let ghost entry = *self;
        let result = self.history.rollback(checkpoint);
        proof {
            raw::lemma_rollback_result(entry.history, self.history, checkpoint, result);
            raw::lemma_history_frame_facts(entry.history, self.history);
            let after = self@.history;
            assert forall|i: int| 0 <= i < after.len() implies ty_le(record_ty((#[trigger] after[i])@), self@.store_ty) by {
                assert(after[i] == entry@.history[i]);
            }
        }
        result
    }
}
} // verus!

#[cfg(feature = "bench-cursor-cache")]
impl ValidatorBuilder {
    /// Benchmark the same compiled rules without retaining history cursors between decisions.
    pub fn finish_without_cursor_cache(mut self) -> Result<Validator, HistoryError> {
        for rule in &mut self.rules {
            rule.runtime.skip_cursor_cache = true;
        }
        self.finish()
    }
}

impl Validator {
    /// Resets the existing per-rule numeric event-work counters.
    #[cfg(feature = "test-util")]
    pub fn reset_work_events(&mut self) {
        for rule in &mut self.rules {
            rule.reset_work_events();
        }
    }

    /// Returns the saturating sum of existing per-rule numeric event-work counters.
    #[cfg(feature = "test-util")]
    pub fn work_events(&self) -> usize {
        self.rules.iter().fold(0usize, |total, rule| {
            total.saturating_add(rule.work_events())
        })
    }
}

/// Registry receipts and preservation of the unconditionally interpreted monitor steps.
#[cfg(verus_keep_ghost)]
pub mod verify {
    use super::*;
    verus! {
    pub open(crate) spec fn validator_history(v: Validator) -> History { v.history }
    pub open(crate) spec fn validator_sources(v: Validator) -> Seq<Rule> { compiled::compiled_sources(v.rules@) }

    pub open(crate) spec fn rule_at(r: CompiledRule, store: Arc<Store>, at: books::Snapshot) -> bool {
        compiled::compiled_wf(r) && compiled::compiled_store(r) == store
            && books::snapshot_extends(compiled::compiled_snapshot(r), at)
            && sem::rule_wf(compiled::source_rule(r)@) && ty_le(sem::rule_ty(compiled::source_rule(r)@), registry_ty(at.fields))
    }

    pub open(crate) spec fn table_at(rs: Seq<CompiledRule>, store: Arc<Store>, at: books::Snapshot) -> bool {
        books::store_wf(*store) && books::snapshot_published(books::registry_id(&*store), at)
            && books::snapshot_wf(at, store.capacity_spec())
            && forall|i: int| 0 <= i < rs.len() ==> rule_at(#[trigger] rs[i], store, at)
    }

    pub(super) proof fn lift_table(rs: Seq<CompiledRule>, store: Arc<Store>, a: books::Snapshot, b: books::Snapshot)
        requires table_at(rs,store,a), books::snapshot_wf(b,store.capacity_spec()),
            books::snapshot_published(books::registry_id(&*store), b), books::snapshot_extends(a,b),
        ensures table_at(rs,store,b),
    {
        lemma_registry_monotone(a.fields,b.fields,store.capacity_spec());
        assert forall|i:int| 0 <= i < rs.len() implies rule_at(#[trigger] rs[i],store,b) by {
            books::lemma_snapshot_extends_transitive(compiled::compiled_snapshot(rs[i]), a, b);
        }
    }

    pub open spec fn rows_typed(h: Seq<Record>, g: TyMap) -> bool {
        forall|i: int| 0 <= i < h.len() ==> ty_le(record_ty((#[trigger] h[i])@), g)
    }

    /// The transaction is the store's actual acquisition, extending *both* retained publications.
    pub open(crate) spec fn acquisition(before: Validator, after: Validator) -> bool {
        books::transaction_frame(&*raw::store_of(before.history), raw::history_snapshot(before.history), before.tx@.after, after.tx@)
    }

    pub proof fn lemma_acquisition(before: Validator, after: Validator)
        requires before.wf(), acquisition(before,after),
        ensures ty_le(before@.store_ty, registry_ty(after.transaction().before.fields)),
            before@.store_fields.subset_of(registry_names(after.transaction().before.fields)),
            before@.capacity == after.transaction().before.book.len(),
            books::transaction_frame(&*raw::store_of(validator_history(before)), raw::history_snapshot(validator_history(before)),
            before.transaction().after, after.transaction()),
    { lemma_registry_monotone(before.tx@.after.fields,after.tx@.before.fields,before@.capacity); }

    /// The store is an upper bound of all retained types. A necessary-and-sufficient comparison
    /// with the record language requires the store itself to be their *least* upper bound.
    pub proof fn lemma_validator_well_typed(v: Validator, q: RecordView)
        requires v.wf(),
        ensures upper_bound(sem::retained_types(v@.rules,sem::history_view(v@.history)), v@.store_ty),
            forall|i:int| 0 <= i < v@.rules.len() ==> sem::rule_consistently_typed(#[trigger] v@.rules[i]),
            compatible(v@.store_ty, record_ty(q)) ==> sem::well_typed(v@.rules, sem::history_view(v@.history), q),
            (forall|b: TyMap| #[trigger] upper_bound(sem::retained_types(v@.rules,sem::history_view(v@.history)),b) ==> ty_le(v@.store_ty,b))
                ==> (sem::well_typed(v@.rules,sem::history_view(v@.history),q) ==> compatible(v@.store_ty,record_ty(q))),
    {
        let h = sem::history_view(v@.history);
        let ts = sem::retained_types(v@.rules, h);
        assert forall|i:int| 0 <= i < ts.len() implies ty_le(#[trigger] ts[i], v@.store_ty) by {
            if i < v.rules@.len() {
                assert(rule_at(v.rules@[i], raw::store_of(v.history), v.tx@.after));
                assert(ts[i] == sem::rule_ty(v@.rules[i]));
            } else {
                let j = i-v.rules@.len();
                assert(ts[i] == record_ty(v@.history[j]@));
            }
        }
        assert forall|i:int| 0 <= i < v@.rules.len() implies sem::rule_consistently_typed(#[trigger] v@.rules[i]) by {
            assert(rule_at(v.rules@[i], raw::store_of(v.history), v.tx@.after));
        }
        junco_core::verify::dsl::lemma_well_typed_extension(v@.rules,h,q,v@.store_ty);
    }

    /// The same equivalence at the actual acquisition, including types introduced since the
    /// prior call. Types introduced by a rolled-back, denied, or partially encoded input count.
    pub proof fn lemma_acquired_well_typed(v: Validator, after: Validator, q: RecordView)
        requires v.wf(), acquisition(v,after),
        ensures ({ let g = registry_ty(after.transaction().before.fields);
            let h = sem::history_view(v@.history);
            &&& compatible(g,record_ty(q)) ==> sem::well_typed(v@.rules,h,q)
            &&& (forall|b:TyMap| #[trigger] upper_bound(sem::retained_types(v@.rules,h),b) ==> ty_le(g,b))
                ==> (sem::well_typed(v@.rules,h,q) ==> compatible(g,record_ty(q)))
        }),
    {
        lemma_validator_well_typed(v,q);
        lemma_acquisition(v,after);
        let h = sem::history_view(v@.history);
        let ts = sem::retained_types(v@.rules,h);
        let g = registry_ty(after.transaction().before.fields);
        assert forall|i:int| 0 <= i < ts.len() implies ty_le(#[trigger] ts[i],g) by { assert(ty_le(ts[i],v@.store_ty)); }
        junco_core::verify::dsl::lemma_well_typed_extension(v@.rules,h,q,g);
    }

    /// The denial's explanation names the violated rule's mode.
    pub open spec fn denial_message(denial: Denial) -> bool {
        denial.message@ == match denial.mode {
            RuleMode::Require => "committed history does not satisfy required past-regex rule"@,
            RuleMode::Forbid => "committed history satisfies forbidden past-regex rule"@,
        }
    }

    /// A check that does not evict preserves trace safety. A suffix alone may be missing
    /// the evidence that permitted one of its events.
    pub proof fn lemma_check_preserves_trace_safe<M>(
        before: ValidatorView, after: ValidatorView, tx: books::Transaction, request: Request<M>,
        result: Result<Decision<M>, HistoryError>)
        requires trace_safe(before), check_frame(before, after, request, result),
            check_step(before, tx, request, result), after.evicted == before.evicted,
        ensures trace_safe(after),
    {
        assert(before.history.skip(0) =~= before.history);
        assert forall|j: int| 0 <= j < after.history.len() implies
            sem::policy_permits(after.rules, #[trigger] after.history[j], after.history.take(j)) by {
            if j < before.history.len() {
                assert(sem::policy_permits(before.rules, before.history[j], before.history.take(j)));
                assert(after.history.take(j) =~= before.history.take(j));
            } else {
                assert(after.history.take(j) =~= before.history);
                assert(after.history[j].field_seq() == request.event.field_seq());
                assert(after.history[j]@ == request.event@);
                assert forall|i:int| 0 <= i < before.rules.len() implies !sem::rule_violated(#[trigger] before.rules[i], after.history[j], before.history) by {
                    assert(!sem::rule_violated(before.rules[i], request.event, before.history));
                }
            }
        }
    }

    /// A `rollback` keeps the trace safe: a prefix of a safe trace is safe.
    pub proof fn lemma_rollback_preserves_trace_safe(
        before: ValidatorView, after: ValidatorView, result: Result<(), HistoryError>)
        requires trace_safe(before), rollback_step(before, after, result),
        ensures trace_safe(after),
    {
        assert forall|j: int| 0 <= j < after.history.len() implies
            sem::policy_permits(after.rules, #[trigger] after.history[j], after.history.take(j)) by {
            assert(sem::policy_permits(before.rules, before.history[j], before.history.take(j)));
            assert(after.history.take(j) =~= before.history.take(j));
        }
    }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use history_syntax::{
        AtomPattern, Comparison, Head, Pattern as P, RegexExpr as R, TestExpr as T, Value,
    };
    use junco_core::limits::LimitError;

    fn document(principal: i64, action: &str, payload: i64) -> Record {
        Record::new([
            ("principal", Value::int(principal)),
            ("action", Value::str(action)),
            ("resource", Value::int(9)),
            ("payload", Value::int(payload)),
        ])
    }
    fn edit() -> Record {
        document(7, "edit", 42)
    }
    fn release() -> Record {
        document(7, "release", 21)
    }
    fn store() -> Arc<Store> {
        Arc::new(Store::new(4).unwrap())
    }
    fn any_head() -> Head {
        Head::new([] as [(&str, P); 0])
    }
    fn prior_edit() -> Rule {
        Rule::new(
            RuleMode::Require,
            Head::new([
                ("principal", P::variable("actor")),
                ("action", P::constant("release")),
                ("resource", P::variable("r")),
            ]),
            R::concat([
                R::all(),
                R::test(T::and([
                    T::atom(
                        Comparison::Eq,
                        AtomPattern::new("principal", P::variable("actor")),
                    ),
                    T::atom(
                        Comparison::Eq,
                        AtomPattern::new("action", P::constant("edit")),
                    ),
                    T::atom(
                        Comparison::Eq,
                        AtomPattern::new("resource", P::variable("r")),
                    ),
                ])),
                R::all(),
            ]),
        )
    }

    #[test]
    fn grants_preserve_event_metadata_and_append_exactly_once() {
        let mut builder = Validator::builder(store());
        builder.add_rule(prior_edit()).unwrap();
        let mut validator = builder.finish().unwrap();
        assert!(
            validator
                .check(Request::new(edit(), ()))
                .unwrap()
                .is_grant()
        );
        assert_eq!(validator.history(), &[edit()]);
        let checkpoint = validator.checkpoint();
        let metadata = alloc::vec![3u8, 1, 4];
        let Decision::Grant(grant) = validator
            .check(Request::new(release(), metadata.clone()))
            .unwrap()
        else {
            panic!("matching prior edit must grant")
        };
        assert_eq!(grant.event, release());
        assert_eq!(grant.metadata, metadata);
        assert_eq!(validator.history(), &[edit(), release()]);
        let other = document(8, "release", 21);
        assert!(
            matches!(validator.check(Request::new(other.clone(), ())).unwrap(), Decision::Denied(Denial { mode: RuleMode::Require, event, .. }) if event == other)
        );
        assert_eq!(validator.history(), &[edit(), release()]);
        assert!(validator.permits(&release()).unwrap());
        assert_eq!(validator.history(), &[edit(), release()]);
        validator.rollback(checkpoint).unwrap();
        assert_eq!(validator.history(), &[edit()]);
    }

    #[test]
    fn first_violation_order_and_empty_tables_are_preserved() {
        for first in [RuleMode::Require, RuleMode::Forbid] {
            let mut builder = Validator::builder(store());
            for mode in [
                first,
                if first == RuleMode::Require {
                    RuleMode::Forbid
                } else {
                    RuleMode::Require
                },
            ] {
                builder
                    .add_rule(Rule::new(
                        mode,
                        any_head(),
                        if mode == RuleMode::Require {
                            R::empty()
                        } else {
                            R::all()
                        },
                    ))
                    .unwrap();
            }
            let mut validator = builder.finish().unwrap();
            assert!(
                matches!(validator.check(Request::new(release(), ())).unwrap(), Decision::Denied(Denial { index: 0, mode, .. }) if mode == first)
            );
            assert!(validator.history().is_empty());
        }
        // The index must distinguish violations with the same mode, after a nonviolating rule.
        let mut builder = Validator::builder(store());
        builder
            .add_rule(Rule::new(RuleMode::Require, any_head(), R::all()))
            .unwrap();
        builder
            .add_rule(Rule::new(RuleMode::Forbid, any_head(), R::all()))
            .unwrap();
        builder
            .add_rule(Rule::new(RuleMode::Forbid, any_head(), R::all()))
            .unwrap();
        let mut validator = builder.finish().unwrap();
        assert!(matches!(
            validator.check(Request::new(release(), ())).unwrap(),
            Decision::Denied(Denial {
                index: 1,
                mode: RuleMode::Forbid,
                ..
            })
        ));
        assert!(validator.history().is_empty());
        let mut empty = Validator::builder(store()).finish().unwrap();
        assert!(empty.permits(&release()).unwrap());
        assert!(empty.check(Request::new(release(), ())).unwrap().is_grant());
        assert_eq!(empty.history(), &[release()]);
    }

    #[test]
    fn append_allocation_error_is_not_a_denial_or_a_grant() {
        let mut validator = Validator::builder(store()).finish().unwrap();
        let _failure = junco_core::observation::fail_reservations_after(0);
        assert!(matches!(
            validator.check(Request::new(edit(), ())),
            Err(HistoryError::AllocationFailed)
        ));
        assert!(validator.history().is_empty());
    }

    struct PublicationFailure;
    impl Limits for PublicationFailure {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Err(LimitError::RegexSizeLimitExceeded { limit: 0 })
        }
    }

    #[test]
    fn evaluation_error_does_not_append_or_become_a_denial() {
        let mut builder = Validator::builder(store());
        builder
            .add_rule(Rule::new(RuleMode::Require, any_head(), R::epsilon()))
            .unwrap();
        let mut validator = builder.finish().unwrap();
        assert!(matches!(
            validator.check_with(
                Request::new(release(), ()),
                &mut PublicationFailure,
                &mut ObservationWorld
            ),
            Err(HistoryError::Limit(_))
        ));
        assert!(validator.history().is_empty());
    }

    #[test]
    fn failed_builder_reservation_drains_a_deep_owned_rule() {
        let mut tail = R::epsilon();
        for _ in 0..4096 {
            tail = R::star(tail);
        }
        let source = Rule::new(RuleMode::Require, any_head(), tail);
        let mut builder = Validator::builder(store());
        {
            let _failure = junco_core::observation::fail_reservations_after(0);
            assert!(matches!(
                builder.add_rule(source),
                Err(CompileError::Runtime(HistoryError::AllocationFailed))
            ));
        }
        assert!(builder.finish().unwrap().permits(&release()).unwrap());
    }
}

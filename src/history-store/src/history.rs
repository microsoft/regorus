// Copyright (c) Microsoft Corporation. All rights reserved.
// Licensed under the MIT License.

//! Numeric and record histories with failure-atomic mutation.
//! Record owners retain erased process-key receipts alongside their local lifecycle registration;
//! mutation preserves identity evidence, while a fork retains its newly issued key receipt.
//! Arc sharing retains native referent identity separately from registry and encoding receipts.
//! Actual source checkpoints and retained owner receipts prove foreign rollback rejection.
//! Iterator conversion retains an ordered suffix. Eviction and truncation invalidate cached
//! decisions by advancing the revision; checkpoints name absolute positions within their owner.

mod retention;

#[cfg(verus_keep_ghost)]
use self::verify::*;
use crate::graph::allocation;
use crate::record::verify as store_spec;
use crate::record::{Store, share_store};
use crate::store::Event;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use history_syntax::Record;
use junco_core::errors::HistoryError;
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
verus! {
impl View for StoredHistory {
    type V = junco_core::verify::history_specs::HistoryStateView;
    closed spec fn view(&self) -> junco_core::verify::history_specs::HistoryStateView {
        junco_core::verify::history_specs::HistoryStateView {
            events: crate::store::verify::events_view(self.events@),
            revision: self.revision as nat,
        }
    }
}

pub proof fn lemma_stored_history_view(stored: StoredHistory)
    ensures stored@ == (junco_core::verify::history_specs::HistoryStateView {
        events: crate::store::verify::events_view(verify::stored_events(&stored)),
        revision: stored.spec_revision() as nat,
    }),
{
    reveal(<StoredHistory as View>::view);
}
}

#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Debug)]
pub struct StoredHistory {
    pub(crate) events: Vec<Event>,
    pub(crate) revision: u64,
    pub(crate) evicted: usize,
    pub(crate) id: usize,
}

#[verus_verify]
impl StoredHistory {
    #[cfg(verus_keep_ghost)]
    verus! {
        pub closed spec fn spec_revision(&self) -> u64 { self.revision }
        pub closed spec fn spec_id(&self) -> usize { self.id }
    }

    #[verus_spec(result => ensures result@ == verify::stored_events(self),
        crate::store::verify::events_view(result@) == self@.events)]
    pub fn as_slice(&self) -> &[Event] {
        proof! { reveal(<StoredHistory as View>::view); }
        &self.events
    }

    /// Return the number of encoded events without exposing mutable storage.
    #[verus_spec(result => ensures result == self@.events.len())]
    pub fn len(&self) -> usize {
        proof! { reveal(<StoredHistory as View>::view); }
        self.events.len()
    }

    /// Return whether the encoded history is empty without exposing storage.
    #[verus_spec(result => ensures result == (self@.events.len() == 0))]
    pub fn is_empty(&self) -> bool {
        proof! { reveal(<StoredHistory as View>::view); }
        self.events.is_empty()
    }

    /// Return the revision invalidating decisions after a shortening transaction.
    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(spec_revision))]
    #[verus_spec(result => ensures result == self@.revision, result == self.spec_revision())]
    pub const fn revision(&self) -> u64 {
        proof! { reveal(<StoredHistory as View>::view); }
        self.revision
    }

    /// Return the immutable process-wide key that names this record in cursor caches.
    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(spec_id))]
    #[verus_spec(result => ensures result == self.spec_id())]
    pub const fn id(&self) -> usize {
        self.id
    }

    #[verus_spec(result => ensures result.events@ == Seq::<Event>::empty(), result.revision == 0,
        verify::stored_events(&result) == Seq::<Event>::empty(), result.spec_revision() == 0,
        result.id == id, result.spec_id() == id, result.evicted == 0)]
    pub(crate) const fn new(id: usize) -> Self {
        Self {
            events: Vec::new(),
            revision: 0,
            evicted: 0,
            id,
        }
    }

    #[verus_spec(result =>
        ensures verify::stored_append_result(*old(self), *final(self), events@, result),
            result != Err(HistoryError::WrongHistoryOwner),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> junco_core::spec::semantics::resource_error(error),
    )]
    pub(crate) fn append_events<L: Limits>(
        &mut self,
        events: &[Event],
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<(), HistoryError> {
        proof! {
            reveal(<StoredHistory as View>::view);
            reveal(StoredHistory::spec_id);
            reveal(StoredHistory::spec_revision);
        }
        proof_decl! { let ghost entry_events = self.events@; }
        proof_decl! { let ghost entry = *self; }
        let previous = self.events.len();
        allocation(world.try_reserve_vec(&mut self.events, events.len()))?;
        limits.enforce_memory()?;
        self.events.extend_from_slice(events);
        if let Err(error) = limits.enforce_memory() {
            self.events.truncate(previous);
            proof! {
                assert(self.events@ =~= entry_events);
                assert(self.id == entry.id && self.revision == entry.revision);
                assert(junco_core::verify::history_specs::history_mutation(entry@, self@));
                assert(verify::stored_events(&*self) == entry_events);
            }
            return Err(error.into());
        }
        proof! {
            assert(crate::store::verify::events_view(self.events@)
                =~= crate::store::verify::events_view(entry_events)
                    + crate::store::verify::events_view(events@));
            assert(self.id == entry.id && self.revision == entry.revision);
            assert(self.events@ == entry_events + events@);
            assert(junco_core::verify::history_specs::history_mutation(entry@, self@));
            assert(verify::stored_events(&*self) == entry_events + events@);
        }
        Ok(())
    }

    #[verus_spec(result =>
        ensures verify::stored_truncate_result(*old(self), *final(self), len, result),
    )]
    pub(crate) fn truncate_events(&mut self, len: usize) -> Result<(), HistoryError> {
        proof! { reveal(<StoredHistory as View>::view); }
        proof_decl! { let ghost entry_events = self.events@; }
        if len < self.events.len() {
            let revision = self
                .revision
                .checked_add(1)
                .ok_or(HistoryError::RevisionExhausted)?;
            self.events.truncate(len);
            self.revision = revision;
            proof! {
                assert(self.events@ == entry_events.take(len as int));
                assert(crate::store::verify::events_view(self.events@)
                    =~= crate::store::verify::events_view(entry_events).take(len as int));
            }
        }
        Ok(())
    }
}

/// An absolute position bound to its history, including events since evicted.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Checkpoint {
    pub(crate) store_id: u64,
    pub(crate) history: usize,
    pub(crate) len: u128,
}

/// Raw committed events and their store-bound numeric encoding.
///
/// Equality and diagnostics observe the original events, not their projections or owner.
/// No mutable slice or numeric record escapes this owner.
#[verus_verify]
pub struct History {
    pub(crate) events: Vec<Record>,
    pub(crate) bytes: usize,
    pub(crate) numeric: StoredHistory,
    pub(crate) store: Arc<Store>,
    #[cfg(verus_keep_ghost)]
    pub(crate) transaction: Ghost<store_spec::Transaction>,
    #[cfg(verus_keep_ghost)]
    pub(crate) lifecycle: Tracked<Lifecycle>,
    #[cfg(verus_keep_ghost)]
    pub(crate) registration: Tracked<store_spec::HistoryRegistration>,
    #[cfg(verus_keep_ghost)]
    pub(crate) global_registration: Tracked<crate::store::HistoryKeyReceipt>,
}

verus! {

/// A checked row paired with its immutable source. Only its issuing store can commit it.
pub struct PreparedRecord<'a> {
    record: &'a Record,
    numeric: Event,
    issuer: u64,
    #[cfg(verus_keep_ghost)]
    observation: Ghost<store_spec::Transaction>,
}

impl<'a> PreparedRecord<'a> {
    pub closed spec fn record_model(&self) -> Record { *self.record }
    pub closed spec fn numeric_model(&self) -> Event { self.numeric }
    pub closed spec fn transaction(&self) -> store_spec::Transaction { self.observation@ }
    pub closed spec fn owner(&self) -> u64 { self.issuer }

    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        store_spec::encode_result(self.transaction(), self.record_model(), Ok(self.numeric_model()))
    }

    /// The capacity-sized row for evaluating policies before deciding whether to commit.
    pub fn numeric(&self) -> (n: Event) ensures n == self.numeric_model() { self.numeric }
}

impl History {
    /// Prepare a candidate once, recording the registry at acquisition and release even on failure.
    pub fn prepare_observed<'a, L: Limits>(&self, candidate: &'a Record, limits: &mut L,
        world: &mut ObservationWorld, Ghost(prior): Ghost<store_spec::Snapshot>)
        -> (out: (Result<PreparedRecord<'a>, HistoryError>, Ghost<store_spec::Transaction>))
        requires history_wf(*self), store_spec::snapshot_published(store_spec::registry_id(&*store_of(*self)), prior),
        ensures store_spec::transaction_frame(&*store_of(*self), history_snapshot(*self), prior, out.1@),
            match out.0 {
                Ok(p) => p.owner() == store_spec::store_id(*store_of(*self)) && p.record_model() == *candidate
                    && p.transaction() == out.1@ && store_spec::encode_result(out.1@, *candidate, Ok(p.numeric_model())),
                Err(e) => store_spec::encode_result(out.1@, *candidate, Err(e)),
            },
    {
        let (encoded, tx) = self.store.encode_observed(candidate, limits, world, Ghost(history_snapshot(*self)), Ghost(prior));
        let result = match encoded {
            Ok(numeric) => Ok(PreparedRecord { record: candidate, numeric, issuer: self.store.id(),
                #[cfg(verus_keep_ghost)] observation: tx }),
            Err(error) => Err(error),
        };
        (result, tx)
    }

    /// Append without encoding again. A candidate prepared in another store is always rejected.
    pub fn push_prepared<L: Limits>(&mut self, prepared: PreparedRecord, limits: &mut L, world: &mut ObservationWorld)
        -> (result: Result<(), HistoryError>)
        requires history_wf(*old(self)), prepared.owner() == store_spec::store_id(*store_of(*old(self))) ==>
            store_spec::transaction_frame(&*store_of(*old(self)), history_snapshot(*old(self)), history_snapshot(*old(self)), prepared.transaction()),
        ensures history_wf(*final(self)), owner_frame(*old(self), *final(self)),
            (result == Err(HistoryError::WrongHistoryOwner)) == (prepared.owner() != store_spec::store_id(*store_of(*old(self)))),
            result matches Err(e) ==> state_frame(*old(self), *final(self)) &&
                (e == HistoryError::WrongHistoryOwner || junco_core::spec::semantics::resource_error(e)),
            result is Ok ==> history_transaction(*final(self)) == prepared.transaction()
                && retained_append(*old(self), *final(self), prepared.numeric_model())
                && raw_events(*final(self)).last().field_seq() == prepared.record_model().field_seq(),
            store_spec::snapshot_extends(history_snapshot(*old(self)), history_snapshot(*final(self))),
            history_transaction(*final(self)) == history_transaction(*old(self)) ||
                (prepared.owner() == store_spec::store_id(*store_of(*old(self))) && history_transaction(*final(self)) == prepared.transaction()),
    {
        if self.store.id() != prepared.issuer { return Err(HistoryError::WrongHistoryOwner); }
        allocation(world.try_reserve_vec(&mut self.events, 1))?;
        proof {
            use_type_invariant(&prepared);
            lemma_correspondence_extends(self.events@, self.numeric.events@, history_snapshot(*self), prepared.transaction().after);
            *self.transaction = prepared.transaction();
        }
        // Include the owned copy in the numeric append's pre- and post-allocation limit checks.
        self.append_encoded(prepared.record.clone(), prepared.numeric, limits, world)
    }

    fn append_encoded<L: Limits>(&mut self, event: Record, encoded: Event, limits: &mut L, world: &mut ObservationWorld)
        -> (result: Result<(), HistoryError>)
        requires history_wf(*old(self)), committed_row(history_snapshot(*old(self)), event, encoded),
        ensures history_wf(*final(self)), owner_frame(*old(self), *final(self)),
            history_transaction(*final(self)) == history_transaction(*old(self)),
            result matches Err(e) ==> state_frame(*old(self), *final(self)) && junco_core::spec::semantics::resource_error(e),
            result is Ok ==> retained_append(*old(self), *final(self), encoded)
                && final(self).events@ == old(self).events@.skip(evicted(*final(self)) - evicted(*old(self))).push(event),
    {
        proof {
            reveal(<StoredHistory as View>::view);
            reveal(StoredHistory::spec_id);
            reveal(StoredHistory::spec_revision);
        }
        let ghost before = *self;
        let (bytes, count, freed) = self.prepare_append(&event)?;
        self.numeric.append_events(&[encoded], limits, world)?;
        self.events.push(event);
        proof {
            assert(self.numeric.events@ == before.numeric.events@.push(encoded));
            assert(stored_events(&self.numeric) =~= stored_events(&before.numeric) + seq![encoded]);
            assert(stored_append_result(before.numeric, self.numeric, seq![encoded], Ok(())));
            assert forall|i: int| 0 <= i < self.events@.len() implies
                committed_row(history_snapshot(*self), self.events@[i], self.numeric.events@[i]) by {
                if i < before.events@.len() {
                    assert(self.events@[i] == before.events@[i] && self.numeric.events@[i] == before.numeric.events@[i]);
                } else { assert(self.events@[i] == event && self.numeric.events@[i] == encoded); }
            }
            self.lifecycle.borrow_mut().advance(self.numeric@);
        }
        self.commit_retention(bytes, count, freed);
        proof {
            assert(self.events@ =~= before.events@.skip(count as int).push(event));
            assert(self.events@.drop_last() =~= before.events@.skip(count as int));
            assert(self.numeric.events@ =~= before.numeric.events@.skip(count as int).push(encoded));
        }
        Ok(())
    }
}
}

#[verus_verify]
impl History {
    #[cfg(verus_keep_ghost)]
    verus! {
        pub closed spec fn spec_id(&self) -> usize { self.numeric.id }
        pub closed spec fn spec_numeric(&self) -> &StoredHistory { &self.numeric }
    }

    /// Returns the numeric record's process-wide key.
    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(spec_id))]
    #[verus_spec(result => ensures result == self.spec_id())]
    pub const fn id(&self) -> usize {
        self.numeric.id
    }

    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(spec_numeric))]
    #[verus_spec(result => ensures *result == *self.spec_numeric())]
    pub fn numeric(&self) -> &StoredHistory {
        &self.numeric
    }

    /// Creates an empty history in `store`, with a fresh process-wide key.
    #[verus_spec(result =>
        requires store_spec::store_wf(*store),
        ensures result matches Ok(history) ==> history_wf(history) && empty_history(history, store),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(e) ==> e == (HistoryError::IdExhausted { domain: "history" }),
    )]
    pub fn new(store: Arc<Store>) -> Result<Self, HistoryError> {
        proof! { store_spec::lemma_empty_snapshot(&*store); }
        proof_decl! {
            let ghost empty = junco_core::verify::history_specs::HistoryStateView {
                events: Seq::empty(), revision: 0,
            };
            let tracked lifecycle = Lifecycle::new(empty);
        }
        #[cfg(verus_keep_ghost)]
        let (id, registration, global_registration) = store.allocate_history_id_for_resource(
            verus_exec_expr! { Ghost(lifecycle.id()) },
            verus_exec_expr! { Tracked(None) },
        )?;
        #[cfg(not(verus_keep_ghost))]
        let (id, _, _) =
            store.allocate_history_id_for_resource(Ghost::assume_new(), Tracked::assume_new())?;
        let numeric = StoredHistory::new(id);
        proof! {
            reveal(<StoredHistory as View>::view);
            assert(crate::store::verify::events_view(numeric.events@) =~= Seq::empty());
            assert(numeric@ == empty);
        }
        proof_decl! { let ghost snapshot = store_spec::empty_snapshot(store.capacity_spec()); }
        Ok(Self {
            events: Vec::new(),
            bytes: 0,
            numeric,
            store,
            #[cfg(verus_keep_ghost)]
            transaction: verus_exec_expr! { Ghost(store_spec::Transaction { before: snapshot, after: snapshot }) },
            #[cfg(verus_keep_ghost)]
            lifecycle: verus_exec_expr! { Tracked(lifecycle) },
            #[cfg(verus_keep_ghost)]
            registration,
            #[cfg(verus_keep_ghost)]
            global_registration,
        })
    }

    /// Creates a history by committing the supplied events in iteration order.
    #[verus_spec(result =>
        requires store_spec::store_wf(*store),
        ensures result matches Ok(history) ==> history_wf(history) && initialized_history(history, store)
            && forall|items: Seq<Record>| junco_core::verify::history_specs::into_iter_yields(events, items)
                ==> evicted(history) <= items.len() && raw_events(history) == items.skip(evicted(history) as int)
                    && (evicted(history) == 0 ==> raw_events(history) == items),
            result matches Err(e) ==> junco_core::spec::semantics::resource_error(e) ||
                exists|r: Record, tx: store_spec::Transaction| #[trigger] rejected_input(store, r, tx, e)
                    && forall|items: Seq<Record>| junco_core::verify::history_specs::into_iter_yields(events, items)
                        ==> items.contains(r),
    )]
    pub fn from_events<I: IntoIterator<Item = Record>>(
        store: Arc<Store>,
        events: I,
    ) -> Result<Self, HistoryError> {
        proof_decl! { let ghost input = events; }
        let convert = I::into_iter;
        let iterator = convert(events);
        proof_decl! { let ghost converted = iterator; }
        proof! { assert(call_ensures(convert, (input,), converted)); }
        let result = Self::from_iterator(store, iterator);
        proof! {
            if let Ok(history) = &result {
                assert forall|items: Seq<Record>|
                    junco_core::verify::history_specs::into_iter_yields(input, items)
                    implies evicted(*history) <= items.len() && raw_events(*history) == items.skip(evicted(*history) as int)
                        && (evicted(*history) == 0 ==> raw_events(*history) == items) by {
                    assert(converted.obeys_prophetic_iter_laws());
                    assert(converted.remaining() == items);
                    if evicted(*history) == 0 { assert(items.skip(0) =~= items); }
                }
            } else if let Err(e) = &result {
                if !junco_core::spec::semantics::resource_error(*e) {
                    let (r, tx) = choose|r: Record, tx: store_spec::Transaction| #[trigger] rejected_input(store, r, tx, *e)
                        && (converted.obeys_prophetic_iter_laws() ==> converted.remaining().contains(r));
                    assert forall|items: Seq<Record>| junco_core::verify::history_specs::into_iter_yields(input, items)
                        implies items.contains(r) by { assert(converted.remaining() == items); }
                }
            }
        }
        result
    }

    // Caller-supplied iterators may be infinite; each yielded event still commits atomically.
    #[allow(
        clippy::question_mark,
        reason = "the error branch proves which iterator item was rejected"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(result =>
        requires store_spec::store_wf(*store),
        ensures result matches Ok(history) ==> history_wf(history) && initialized_history(history, store)
            && (iterator.obeys_prophetic_iter_laws() ==> evicted(history) <= iterator.remaining().len()
                && history.events@ == iterator.remaining().skip(evicted(history) as int)),
            result matches Err(e) ==> junco_core::spec::semantics::resource_error(e) ||
                exists|r: Record, tx: store_spec::Transaction| #[trigger] rejected_input(store, r, tx, e)
                    && (iterator.obeys_prophetic_iter_laws() ==> iterator.remaining().contains(r)),
    )]
    fn from_iterator<I: Iterator<Item = Record>>(
        store: Arc<Store>,
        iterator: I,
    ) -> Result<Self, HistoryError> {
        proof_decl! { let ghost original_iterator = iterator; }
        let mut remaining = iterator;
        let mut limits = store.limiter();
        let mut history = Self::new(store)?;
        proof! { assert(original_iterator.remaining().skip(0) =~= original_iterator.remaining()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant history_wf(history),
            initialized_history(history, store),
            original_iterator == iterator,
            remaining.obeys_prophetic_iter_laws() == original_iterator.obeys_prophetic_iter_laws(),
            remaining.obeys_prophetic_iter_laws() ==>
                evicted(history) <= original_iterator.remaining().len() &&
                history.events@ + remaining.remaining() == original_iterator.remaining().skip(evicted(history) as int)))]
        loop {
            proof_decl! { let ghost prefix = history.events@; }
            proof_decl! { let ghost start = evicted(history); }
            proof_decl! { let ghost tail = remaining; }
            match remaining.next() {
                Some(event) => {
                    if let Err(e) = history.push_with(event, &mut limits, &mut ObservationWorld) {
                        proof! {
                            if !junco_core::spec::semantics::resource_error(e) {
                                assert(rejected_input(store, event, history_transaction(history), e));
                                if original_iterator.obeys_prophetic_iter_laws() {
                                    assert(tail.remaining()[0] == event);
                                    let source = original_iterator.remaining();
                                    assert((prefix + tail.remaining())[prefix.len() as int] == event);
                                    assert(source.skip(start as int)[prefix.len() as int] == event);
                                    assert(original_iterator.remaining()[(start + prefix.len()) as int] == event);
                                }
                            }
                        }
                        return Err(e);
                    }
                    proof! {
                        if original_iterator.obeys_prophetic_iter_laws() {
                            let k = evicted(history) - start;
                            assert(tail.remaining() =~= seq![event] + remaining.remaining());
                            assert(history.events@ + remaining.remaining() =~= (prefix + tail.remaining()).skip(k));
                            assert(history.events@ + remaining.remaining() =~=
                                original_iterator.remaining().skip(evicted(history) as int));
                        }
                    }
                }
                None => {
                    proof! {
                        assert(history_wf(history));
                        if original_iterator.obeys_prophetic_iter_laws() {
                            assert(remaining.remaining().len() == 0);
                            assert(history.events@ =~= original_iterator.remaining().skip(evicted(history) as int));
                        }
                    }
                    return Ok(history);
                }
            }
        }
    }

    /// Appends one original event and its numeric encoding atomically.
    #[verus_spec(result =>
        requires history_wf(*old(self)),
        ensures history_wf(*final(self)), push_result(*old(self), *final(self), event, result),
    )]
    pub fn push(&mut self, event: Record) -> Result<(), HistoryError> {
        self.push_with(event, &mut self.store.limiter(), &mut ObservationWorld)
    }

    #[verus_spec(result =>
        requires history_wf(*old(self)),
        ensures history_wf(*final(self)), push_result(*old(self), *final(self), event, result),
    )]
    pub fn push_with<L: Limits>(
        &mut self,
        event: Record,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<(), HistoryError> {
        proof_decl! { let ghost before = *self; }
        proof! {
            reveal(<StoredHistory as View>::view);
            reveal(StoredHistory::spec_id);
            reveal(StoredHistory::spec_revision);
        }
        allocation(world.try_reserve_vec(&mut self.events, 1))?;
        #[cfg(verus_keep_ghost)]
        let (encoded, transaction) = self.store.encode_observed(
            &event,
            limits,
            world,
            verus_exec_expr! { Ghost(history_snapshot(before)) },
            verus_exec_expr! { Ghost(history_snapshot(before)) },
        );
        #[cfg(not(verus_keep_ghost))]
        let encoded = self.store.encode_record(&event, limits, world);
        proof! {
            *self.transaction = transaction@;
            lemma_correspondence_extends(before.events@, before.numeric.events@,
                history_snapshot(before), transaction@.after);
        }
        let encoded = encoded?;
        proof! { assert(exists|n: Event| #[trigger] store_spec::encode_result(transaction@, event, Ok(n))); }
        self.append_encoded(event, encoded, limits, world)
    }

    /// Shortens the history; equal or larger lengths are no-ops.
    #[verus_spec(result =>
        requires history_wf(*old(self)),
        ensures history_wf(*final(self)), truncate_result(*old(self), *final(self), len, result),
    )]
    pub fn truncate(&mut self, len: usize) -> Result<(), HistoryError> {
        proof_decl! { let ghost before = *self; }
        proof! { reveal(<StoredHistory as View>::view); }
        self.numeric.truncate_events(len)?;
        if len < self.events.len() {
            self.uncharge_tail(len);
        }
        self.events.truncate(len);
        proof! {
            if len < before.events@.len() {
                assert(self.events@ == before.events@.take(len as int));
            }
            assert forall|i: int| 0 <= i < self.events@.len() implies
                committed_row(history_snapshot(*self), self.events@[i], self.numeric.events@[i]) by {
                assert(self.events@[i] == before.events@[i]);
                assert(self.numeric.events@[i] == before.numeric.events@[i]);
            }
            self.lifecycle.borrow_mut().advance(self.numeric@);
            assert(owner_frame(before, *self));
            assert(self.transaction@ == before.transaction@);
            assert(junco_core::verify::history_specs::history_mutation(before.numeric@, self.numeric@));
            if len < before.events@.len() {
                assert(self.numeric.events@ == before.numeric.events@.take(len as int));
                assert(self.numeric.revision == before.numeric.revision + 1);
            } else {
                assert(self.events@ =~= before.events@);
                assert(self.numeric.events@ == before.numeric.events@);
                assert(self.numeric.revision == before.numeric.revision);
                assert(state_frame(before, *self));
            }
            assert(truncate_result(before, *self, len, Ok(())));
        }
        Ok(())
    }

    /// Restores an owned checkpoint still within the retained window.
    #[verus_spec(result =>
        requires history_wf(*old(self)),
        ensures history_wf(*final(self)), rollback_result(*old(self), *final(self), checkpoint, result),
    )]
    pub fn rollback(&mut self, checkpoint: Checkpoint) -> Result<(), HistoryError> {
        if checkpoint.store_id != self.store.id() || checkpoint.history != self.numeric.id {
            return Err(HistoryError::WrongCheckpointOwner);
        }
        let start = self.numeric.evicted as u128;
        if checkpoint.len < start {
            return Err(HistoryError::CheckpointEvicted);
        }
        let target = checkpoint.len - start;
        if target > self.events.len() as u128 {
            return Err(HistoryError::CheckpointBeyondHistory);
        }
        self.truncate(target as usize)
    }

    /// Clones the records and copies their existing encodings, without interning them again.
    /// The fork shares the store, but has a fresh key and revision zero.
    #[verus_spec(result =>
        requires history_wf(*self),
        ensures result matches Ok(history) ==> history_wf(history) && clone_result(*self, history),
    )]
    pub fn try_clone(&self) -> Result<Self, HistoryError> {
        self.try_clone_with(&mut self.store.limiter(), &mut ObservationWorld)
    }

    #[verus_spec(result =>
        requires history_wf(*self),
        ensures result matches Ok(history) ==> history_wf(history) && clone_result(*self, history),
    )]
    pub(crate) fn try_clone_with<L: Limits>(
        &self,
        limits: &mut L,
        world: &mut ObservationWorld,
    ) -> Result<Self, HistoryError> {
        let mut events = Vec::<Record>::new();
        allocation(world.try_reserve_vec_exact(&mut events, self.events.len()))?;
        let mut numeric_events = Vec::new();
        allocation(world.try_reserve_vec_exact(&mut numeric_events, self.numeric.events.len()))?;
        limits.enforce_memory()?;
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant index <= self.events@.len(),
            events@.len() == index,
            forall|i: int| 0 <= i < index ==> (#[trigger] events@[i]).field_seq() == self.events@[i].field_seq(),
            numeric_events@ == self.numeric.events@.take(index as int),
            history_wf(*self),
            decreases self.events@.len() - index))]
        while index < self.events.len() {
            events.push(self.events[index].clone());
            numeric_events.push(self.numeric.events[index]);
            index += 1;
        }
        limits.enforce_memory()?;
        proof_decl! {
            let ghost copied = junco_core::verify::history_specs::HistoryStateView {
                events: crate::store::verify::events_view(numeric_events@), revision: 0,
            };
            let tracked lifecycle = Lifecycle::new(copied);
        }
        #[cfg(verus_keep_ghost)]
        let (id, registration, global_registration) = self.store.allocate_history_id_for_resource(
            verus_exec_expr! { Ghost(lifecycle.id()) },
            verus_exec_expr! { Tracked(Some(self.registration.borrow())) },
        )?;
        #[cfg(not(verus_keep_ghost))]
        let (id, _, _) = self
            .store
            .allocate_history_id_for_resource(Ghost::assume_new(), Tracked::assume_new())?;
        // Move the copied buffer into the fresh record; no event is copied twice.
        let numeric = StoredHistory {
            events: numeric_events,
            revision: 0,
            evicted: 0,
            id,
        };
        proof! { reveal(<StoredHistory as View>::view); }
        let clone = Self {
            events,
            bytes: self.bytes,
            numeric,
            store: share_store(&self.store),
            #[cfg(verus_keep_ghost)]
            transaction: self.transaction,
            #[cfg(verus_keep_ghost)]
            lifecycle: verus_exec_expr! { Tracked(lifecycle) },
            #[cfg(verus_keep_ghost)]
            registration,
            #[cfg(verus_keep_ghost)]
            global_registration,
        };
        clone.charge_clone();
        proof! {
            assert(same_rows(clone.events@, self.events@));
            assert forall|i: int| 0 <= i < clone.events@.len() implies
                committed_row(history_snapshot(clone), clone.events@[i], clone.numeric.events@[i]) by {
                assert(clone.events@[i].field_seq() == self.events@[i].field_seq());
                assert(clone.numeric.events@[i] == self.numeric.events@[i]);
                assert(committed_row(history_snapshot(*self), self.events@[i], self.numeric.events@[i]));
            }
            assert(clone.numeric.events@ == self.numeric.events@);
            assert(clone.numeric.revision == 0);
            assert(clone.store == self.store);
            assert(clone.numeric.id > self.numeric.id);
            assert(history_wf(clone));
            assert(clone_result(*self, clone));
        }
        Ok(clone)
    }

    /// Returns the original committed events, including all named fields.
    #[verus_spec(result => ensures result@ == raw_events(*self))]
    pub fn as_slice(&self) -> &[Record] {
        &self.events
    }

    /// Iterates the original committed events in order.
    pub fn iter(&self) -> core::slice::Iter<'_, Record> {
        self.events.iter()
    }

    /// Returns the number of committed events.
    #[verus_spec(result => ensures result == raw_events(*self).len())]
    pub fn len(&self) -> usize {
        self.events.len()
    }

    /// Returns whether the history is empty.
    #[verus_spec(result => ensures result == (raw_events(*self).len() == 0))]
    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    /// Captures a reusable owner-specific length marker.
    #[verus_spec(result => ensures checkpoint_matches(*self, result))]
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            store_id: self.store.id(),
            history: self.numeric.id,
            len: self.numeric.evicted as u128 + self.events.len() as u128,
        }
    }

    /// Returns the shared store binding this history's numeric events.
    #[verus_spec(result => ensures *result == store_of(*self),
        junco_core::verify::history_assumptions::arc_identity(*result)
            == junco_core::verify::history_assumptions::arc_identity(store_of(*self)))]
    pub fn store(&self) -> &Arc<Store> {
        &self.store
    }
}

impl fmt::Debug for History {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("History")
            .field(&self.events)
            .finish()
    }
}

impl PartialEq for History {
    fn eq(&self, other: &Self) -> bool {
        self.events == other.events
    }
}

impl Eq for History {}

/// Published registry snapshots, committed rows and numeric lifecycle receipts.
#[cfg(verus_keep_ghost)]
pub mod verify {
    use super::*;
    use history_syntax::spec::records::{RecordView, record_ty, record_wf, ty_le, upper_bound};
    use junco_core::compile::{lemma_registry_monotone, registry_ty};
    use junco_core::spec::semantics::{history_view, history_well_typed};
    use junco_core::verify::history_specs::{
        HistoryStateView, history_mutation, lemma_revision_chain_preserves_prefix,
    };
    use junco_core::verify::record_language;
    use vstd::prelude::*;
    use vstd::resource::Loc;
    use vstd::resource::map::{GhostMapAuth, GhostPersistentPointsTo};

    verus! {
    broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

    pub open(super) spec fn stored_events(stored: &StoredHistory) -> Seq<Event> { stored.events@ }

    pub open(super) spec fn stored_evicted(stored: StoredHistory) -> nat { stored.evicted as nat }

    /// Failure-atomic numeric append, retaining record identity and lifecycle compatibility.
    pub open spec fn stored_append_result(before: StoredHistory, after: StoredHistory,
        events: Seq<Event>, result: Result<(), HistoryError>) -> bool {
        after.spec_id() == before.spec_id() && after.spec_revision() == before.spec_revision()
        && stored_evicted(after) == stored_evicted(before)
        && history_mutation(before@, after@)
        && match result {
            Ok(()) => stored_events(&after) == stored_events(&before) + events,
            Err(_) => stored_events(&after) == stored_events(&before),
        }
    }

    /// Exact numeric truncation table; only a proper shrink consumes a revision.
    pub open spec fn stored_truncate_result(before: StoredHistory, after: StoredHistory,
        len: usize, result: Result<(), HistoryError>) -> bool {
        after.spec_id() == before.spec_id() && history_mutation(before@, after@)
        && stored_evicted(after) == stored_evicted(before)
        && if len >= stored_events(&before).len() {
            result == Ok(()) && after@ == before@
            && stored_events(&after) == stored_events(&before) && after.spec_revision() == before.spec_revision()
        } else if before.spec_revision() == u64::MAX {
            result == Err(HistoryError::RevisionExhausted) && after@ == before@
            && stored_events(&after) == stored_events(&before) && after.spec_revision() == before.spec_revision()
        } else {
            result == Ok(()) && stored_events(&after) == stored_events(&before).take(len as int)
            && after.spec_revision() == before.spec_revision() + 1
        }
    }

    /// Expose every numeric truncate case and its public record observations.
    pub proof fn lemma_stored_truncate_result_facts(
        before: StoredHistory, after: StoredHistory, len: usize, result: Result<(), HistoryError>,
    )
        requires stored_truncate_result(before, after, len, result),
        ensures
            after.spec_id() == before.spec_id(), history_mutation(before@, after@),
            before@.events.len() == stored_events(&before).len(),
            after@.events.len() == stored_events(&after).len(),
            before@.revision == before.spec_revision() as nat,
            after@.revision == after.spec_revision() as nat,
            if len >= before@.events.len() {
                result == Ok(()) && after@ == before@
                && stored_events(&after) == stored_events(&before)
                && after.spec_revision() == before.spec_revision()
            } else if before.spec_revision() == u64::MAX {
                result == Err(HistoryError::RevisionExhausted) && after@ == before@
                && stored_events(&after) == stored_events(&before)
                && after.spec_revision() == before.spec_revision()
            } else {
                result == Ok(())
                && stored_events(&after) == stored_events(&before).take(len as int)
                && after@.events == before@.events.take(len as int)
                && after.spec_revision() == before.spec_revision() + 1
                && after@.revision == before@.revision + 1
            },
    {
        super::lemma_stored_history_view(before);
        super::lemma_stored_history_view(after);
        if len < stored_events(&before).len() && before.spec_revision() < u64::MAX {
            assert(after@.events =~= before@.events.take(len as int));
        }
    }


    impl History {
        pub open(super) spec fn lifecycle_model(&self) -> Lifecycle { self.lifecycle@ }
        pub open(super) spec fn registration_model(&self) -> store_spec::HistoryRegistration { self.registration@ }
        pub open(super) spec fn global_registration_model(&self) -> crate::store::HistoryKeyReceipt {
            self.global_registration@
        }

        pub proof fn lifecycle_ref(tracked &self) -> (tracked reference: &Lifecycle)
            requires history_wf(*self),
            ensures *reference == self.lifecycle_model(),
                reference.wf(), reference.state() == (*self.spec_numeric())@,
                reference.id() == self.registration_model().value(),
        { self.lifecycle.borrow() }

        pub proof fn registration_ref(tracked &self) -> (tracked reference: &store_spec::HistoryRegistration)
            requires history_wf(*self),
            ensures *reference == self.registration_model(),
                reference.id() == store_spec::registry_id(&*store_of(*self)),
                reference.key() == self.spec_id(), reference.value() == self.lifecycle_model().id(),
        { self.registration.borrow() }

        pub(crate) proof fn history_key_receipt_ref(tracked &self)
            -> (tracked reference: &crate::store::HistoryKeyReceipt)
            requires history_wf(*self),
            ensures *reference == self.global_registration_model(),
                reference.id() == crate::store::verify::history_authority(),
                reference.key() == self.spec_id(),
                reference.value() == (crate::store::HistoryIssuer::Record {
                    store: store_spec::registry_id(&*store_of(*self)),
                    lifecycle: self.lifecycle_model().id(),
                }),
        { self.global_registration.borrow() }
    }

    pub proof fn lemma_history_wf(history: History)
        requires history_wf(history),
        ensures store_spec::store_wf(*store_of(history)),
            history.registration_model().id() == store_spec::registry_id(&*store_of(history)),
            history.registration_model().key() == history.spec_id(),
            history.spec_id() == history.spec_numeric().spec_id(),
            raw_events(history).len() == stored_events(history.spec_numeric()).len(),
            history.lifecycle_model().wf(), history.lifecycle_model().state() == (*history.spec_numeric())@,
            history.lifecycle_model().id() == history.registration_model().value(),
            store_spec::snapshot_wf(history_snapshot(history), store_of(history).capacity_spec()),
            store_spec::snapshot_published(store_spec::registry_id(&*store_of(history)), history_snapshot(history)),
            correspondence(raw_events(history), stored_events(history.spec_numeric()), history_snapshot(history)),
    { reveal(history_wf); }

    pub type Snapshot = GhostPersistentPointsTo<nat, HistoryStateView>;

    /// Only actual numeric transactions append to this ghost-only lifecycle ledger.
    pub tracked struct Lifecycle {
        pub(crate) authority: GhostMapAuth<nat, HistoryStateView>,
        pub(crate) current: Snapshot,
        pub(crate) ghost states: Seq<HistoryStateView>,
    }

    impl Lifecycle {
        pub closed spec fn id(self) -> Loc { self.authority.id() }

        pub closed spec fn state(self) -> HistoryStateView { self.states.last() }

        pub closed spec fn wf(self) -> bool {
            self.states.len() > 0 && self.states[0].revision <= u64::MAX
            && (forall|i: nat| #[trigger] self.authority@.contains_key(i) == (i < self.states.len())
                && (i < self.states.len() ==> self.authority@[i] == self.states[i as int]))
            && (forall|i: int| 0 < i < self.states.len()
                ==> #[trigger] history_mutation(self.states[i - 1], self.states[i]))
            && self.current.id() == self.id() && self.current.key() == self.states.len() - 1
            && self.current.value() == self.state()
        }

        pub proof fn new(state: HistoryStateView) -> (tracked result: Self)
            requires state.revision <= u64::MAX,
            ensures result.wf(), result.state() == state,
        {
            let tracked (mut authority, empty) = GhostMapAuth::new(Map::<nat, HistoryStateView>::empty());
            let tracked current = authority.insert(0, state).persist();
            Self { authority, current, states: seq![state] }
        }

        pub proof fn advance(tracked &mut self, next: HistoryStateView)
            requires old(self).wf(), history_mutation(old(self).state(), next),
            ensures final(self).wf(), final(self).id() == old(self).id(), final(self).state() == next,
        {
            let ghost previous = self.states;
            let tracked current = self.authority.insert(previous.len(), next).persist();
            self.current = current;
            self.states = previous.push(next);
            assert forall|i: nat| self.authority@.contains_key(i) == (i < self.states.len())
                && (i < self.states.len() ==> self.authority@[i] == self.states[i as int]) by {
                if i < previous.len() { assert(self.states[i as int] == previous[i as int]); }
            }
            assert forall|i: int| 0 < i < self.states.len() implies
                #[trigger] history_mutation(self.states[i - 1], self.states[i]) by {
                if i < previous.len() {
                    assert(history_mutation(previous[i - 1], previous[i]));
                } else {
                    assert(self.states[i - 1] == previous.last());
                    assert(self.states[i] == next);
                }
            }
        }

        pub proof fn observe(tracked &self) -> (tracked result: Snapshot)
            requires self.wf(),
            ensures result.id() == self.id(), result.value() == self.state(),
        {
            self.current.duplicate()
        }

        pub proof fn validate(tracked &self, tracked snapshot: &Snapshot)
            requires self.wf(), snapshot.id() == self.id(),
            ensures snapshot.value().revision <= self.state().revision,
                snapshot.value().revision == self.state().revision
                    ==> snapshot.value().events.is_prefix_of(self.state().events),
        {
            snapshot.agree(&self.authority);
            let index = snapshot.key();
            assert(index < self.states.len());
            assert(self.states[index as int] == snapshot.value());
            let suffix = self.states.subrange(index as int, self.states.len() as int);
            assert(suffix.len() > 0);
            assert(suffix.first() == snapshot.value());
            assert(suffix.last() == self.state());
            assert forall|i: int| 0 < i < suffix.len() implies
                #[trigger] history_mutation(suffix[i - 1], suffix[i]) by {
                assert(suffix[i - 1] == self.states[index + i - 1]);
                assert(suffix[i] == self.states[index + i]);
                assert(history_mutation(self.states[index + i - 1], self.states[index + i]));
            }
            lemma_revision_chain_preserves_prefix(suffix);
        }
    }

    pub open(super) spec fn raw_events(history: History) -> Seq<Record> {
        history.events@
    }

    /// Number of events removed from the front since construction (or fork).
    pub open(super) spec fn evicted(history: History) -> nat { stored_evicted(history.numeric) }

    pub open(super) spec fn store_of(history: History) -> Arc<Store> {
        history.store
    }

    pub open(super) spec fn initialized_history(history: History, store: Arc<Store>) -> bool {
        history.store == store && history.numeric.revision <= evicted(history)
            && (store.config().mlimit is None ==> evicted(history) == 0)
    }

    pub open(super) spec fn empty_history(history: History, store: Arc<Store>) -> bool {
        initialized_history(history, store) && history.events@ == Seq::empty()
            && history.numeric.events@ == Seq::<Event>::empty() && evicted(history) == 0
    }

    pub open(super) spec fn checkpoint_matches(history: History, checkpoint: Checkpoint) -> bool {
        checkpoint.store_id == store_spec::store_id(*history.store)
            && checkpoint.history == history.numeric.id && checkpoint.len == evicted(history) + history.events@.len()
    }

    pub open(super) spec fn rollback_result(before: History, after: History,
        checkpoint: Checkpoint, result: Result<(), HistoryError>) -> bool {
        history_wf(after) && owner_frame(before, after) && after.transaction@ == before.transaction@
        && (result is Err ==> state_frame(before, after))
        && if checkpoint.store_id != store_spec::store_id(*before.store) || checkpoint.history != before.numeric.id {
            result == Err(HistoryError::WrongCheckpointOwner) && state_frame(before, after)
        } else if checkpoint_target(before, checkpoint) < 0 {
            result == Err(HistoryError::CheckpointEvicted) && state_frame(before, after)
        } else if checkpoint_target(before, checkpoint) > before.events@.len() {
            result == Err(HistoryError::CheckpointBeyondHistory) && state_frame(before, after)
        } else {
            truncate_result(before, after, checkpoint_target(before, checkpoint) as usize, result)
        }
    }

    pub open spec fn committed_row(snapshot: store_spec::Snapshot, record: Record, numeric: Event) -> bool {
        record_wf(record) && ty_le(record_ty(record@), registry_ty(snapshot.fields))
            && store_spec::record_encoded(snapshot, record@, numeric)
    }

    pub open spec fn correspondence(raw: Seq<Record>, numeric: Seq<Event>, snapshot: store_spec::Snapshot) -> bool {
        raw.len() == numeric.len() && forall|i: int| 0 <= i < raw.len()
            ==> committed_row(snapshot, raw[i], numeric[i])
    }

    /// Last encoding transaction, or the empty publication for a new history.
    pub open(super) spec fn history_transaction(history: History) -> store_spec::Transaction {
        history.transaction@
    }

    pub open spec fn history_snapshot(history: History) -> store_spec::Snapshot {
        history_transaction(history).after
    }

    /// The failing row was encoded against these two actual publications of the iterator's store.
    pub open spec fn rejected_input(store: Arc<Store>, record: Record, tx: store_spec::Transaction, e: HistoryError) -> bool {
        store_spec::transaction_frame(&*store, tx.before, tx.before, tx) && store_spec::encode_result(tx, record, Err(e))
    }

    pub open(super) spec fn history_wf(history: History) -> bool {
        store_spec::store_wf(*history.store)
        && history.registration@.id() == store_spec::registry_id(&*history.store)
        && history.registration@.key() == history.numeric.id
        && history.events@.len() == history.numeric.events@.len()
        && history.lifecycle@.wf() && history.lifecycle@.state() == history.numeric@
        && history.lifecycle@.id() == history.registration@.value()
        && history.global_registration@.id() == crate::store::verify::history_authority()
        && history.global_registration@.key() == history.numeric.id
        && history.global_registration@.value() == (crate::store::HistoryIssuer::Record {
            store: store_spec::registry_id(&*history.store),
            lifecycle: history.lifecycle@.id(),
        })
        && store_spec::snapshot_wf(history_snapshot(history), history.store.capacity_spec())
        && store_spec::snapshot_published(store_spec::registry_id(&*history.store), history_snapshot(history))
        && correspondence(history.events@, history.numeric.events@, history_snapshot(history))
    }

    pub open spec fn raw_word(history: History) -> Seq<RecordView> {
        history_view(raw_events(history))
    }

    pub proof fn lemma_history_well_typed(history: History)
        requires history_wf(history),
        ensures history_well_typed(raw_word(history)),
    {
        let types = raw_word(history).map_values(|r: RecordView| record_ty(r));
        let gamma = registry_ty(history_snapshot(history).fields);
        assert forall|i: int| 0 <= i < types.len() implies ty_le(#[trigger] types[i], gamma) by {
            assert(committed_row(history_snapshot(history), history.events@[i], history.numeric.events@[i]));
        }
        assert(upper_bound(types, gamma));
    }

    pub open(super) spec fn owner_frame(before: History, after: History) -> bool {
        after.store == before.store && after.numeric.id == before.numeric.id
            && after.lifecycle@.id() == before.lifecycle@.id()
            && after.global_registration@.id() == before.global_registration@.id()
            && after.global_registration@.key() == before.global_registration@.key()
            && after.global_registration@.value() == before.global_registration@.value()
    }

    pub open(super) spec fn state_frame(before: History, after: History) -> bool {
        owner_frame(before, after) && after.events@ == before.events@
            && after.numeric.events@ == before.numeric.events@
            && after.numeric.revision == before.numeric.revision
            && evicted(after) == evicted(before) && after.bytes == before.bytes
    }

    /// A resource failure can precede encoding, interrupt encoding, or prevent committing an encoded row.
    pub open spec fn failed_push_encoding(before: History, after: History, event: Record, error: HistoryError) -> bool {
        let prior = history_snapshot(before);
        let tx = history_transaction(after);
        let resource = junco_core::spec::semantics::resource_error(error);
        (resource && tx == history_transaction(before)) || (store_spec::transaction_frame(&*store_of(before), prior, prior, tx)
            && (store_spec::encode_result(tx, event, Err(error))
                || (resource && exists|n: Event| #[trigger] store_spec::encode_result(tx, event, Ok(n)))))
    }

    /// Oldest-first eviction followed by one commit; only a nonempty eviction changes the revision.
    pub open spec fn retained_append(before: History, after: History, encoded: Event) -> bool {
        let k = evicted(after) - evicted(before);
        0 <= k <= raw_events(before).len() && (store_of(before).config().mlimit is None ==> k == 0)
            && raw_events(after).len() == raw_events(before).len() - k + 1
            && raw_events(after).drop_last() == raw_events(before).skip(k)
            && stored_events(after.spec_numeric()) == stored_events(before.spec_numeric()).skip(k).push(encoded)
            && after.spec_numeric().spec_revision() == before.spec_numeric().spec_revision() + (if k == 0 { 0int } else { 1int })
    }

    pub open(super) spec fn push_result(
        before: History, after: History, event: Record, result: Result<(), HistoryError>,
    ) -> bool {
        history_wf(after) && owner_frame(before, after)
        && junco_core::verify::history_specs::no_invariant_failure(result)
        && store_spec::snapshot_extends(history_snapshot(before), history_snapshot(after))
        && match result {
            Err(e) => state_frame(before, after) && failed_push_encoding(before, after, event, e),
            Ok(()) => store_spec::transaction_frame(&*before.store, history_snapshot(before), history_snapshot(before), history_transaction(after))
                && store_spec::encode_result(history_transaction(after), event, Ok(after.numeric.events@.last()))
                && retained_append(before, after, after.numeric.events@.last())
                && after.events@ == before.events@.skip(evicted(after) - evicted(before)).push(event),
        }
    }

    pub proof fn lemma_state_frame_facts(before: History, after: History)
        requires state_frame(before, after),
        ensures raw_events(after) == raw_events(before), store_of(after) == store_of(before),
            stored_events(after.spec_numeric()) == stored_events(before.spec_numeric()),
            after.spec_numeric().spec_revision() == before.spec_numeric().spec_revision(),
            evicted(after) == evicted(before),
    {}

    pub proof fn lemma_checkpoint_matches(history: History, checkpoint: Checkpoint)
        requires checkpoint_matches(history, checkpoint),
        ensures checkpoint_owned(history, checkpoint), checkpoint_len(checkpoint) == evicted(history) + raw_events(history).len(),
    {}

    pub proof fn lemma_checkpoint_owner_preserved(before: History, after: History, checkpoint: Checkpoint)
        requires owner_frame(before, after),
        ensures checkpoint_owned(before, checkpoint) == checkpoint_owned(after, checkpoint),
    {}

    pub proof fn lemma_distinct_checkpoint_owner(left: History, right: History, checkpoint: Checkpoint)
        requires checkpoint_matches(left, checkpoint), store_spec::store_id(*store_of(left)) != store_spec::store_id(*store_of(right)),
        ensures !checkpoint_owned(right, checkpoint),
    {}

    /// Boundary harness for the exact numeric table, not a forged owner lifecycle.
    #[doc(hidden)]
    pub fn revision_boundary_record(id: usize, events: Vec<Event>) -> (stored: StoredHistory)
        ensures stored.spec_id() == id, stored.spec_revision() == u64::MAX,
            stored_events(&stored) == events@,
    { StoredHistory { id, revision: u64::MAX, evicted: 0, events } }

    #[doc(hidden)]
    pub fn truncate_boundary_record(stored: &mut StoredHistory, len: usize) -> (result: Result<(), HistoryError>)
        ensures stored_truncate_result(*old(stored), *final(stored), len, result),
    { stored.truncate_events(len) }

    pub proof fn lemma_initialized_history_facts(history: History, store: Arc<Store>)
        requires initialized_history(history, store),
        ensures store_of(history) == store, history.spec_numeric().spec_revision() <= evicted(history),
            store.config().mlimit is None ==> evicted(history) == 0 && history.spec_numeric().spec_revision() == 0,
    {}

    pub proof fn lemma_clone_facts(before: History, after: History, checkpoint: Checkpoint)
        requires clone_result(before, after), checkpoint_matches(before, checkpoint),
        ensures same_rows(raw_events(after), raw_events(before)), store_of(after) == store_of(before),
            after.spec_numeric().spec_revision() == 0, evicted(after) == 0, after.spec_id() != before.spec_id(),
            !checkpoint_owned(after, checkpoint),
    {}

    pub proof fn lemma_empty_history(history: History, store: Arc<Store>)
        requires history_wf(history), empty_history(history, store),
        ensures raw_events(history) == Seq::empty(), store_of(history) == store,
            store_spec::store_wf(*store), history.spec_numeric().spec_revision() == 0, evicted(history) == 0,
    {}

    pub proof fn lemma_push_result(before: History, after: History, event: Record,
        result: Result<(), HistoryError>)
        requires push_result(before, after, event, result),
        ensures history_wf(after), owner_frame(before, after), store_of(after) == store_of(before),
            junco_core::verify::history_specs::no_invariant_failure(result),
            store_spec::snapshot_extends(history_snapshot(before), history_snapshot(after)),
            result matches Err(e) ==> state_frame(before, after) && failed_push_encoding(before, after, event, e),
            result is Ok ==> retained_append(before, after, stored_events(after.spec_numeric()).last())
                && raw_events(after) == raw_events(before).skip(evicted(after) - evicted(before)).push(event)
                && store_spec::transaction_frame(&*store_of(before), history_snapshot(before), history_snapshot(before), history_transaction(after))
                && store_spec::encode_result(history_transaction(after), event, Ok(stored_events(after.spec_numeric()).last())),
    {}

    pub proof fn lemma_push_input_complete(before: History, after: History, event: Record, result: Result<(), HistoryError>)
        requires push_result(before, after, event, result), record_wf(event),
            history_syntax::spec::records::compatible(registry_ty(history_transaction(after).before.fields), record_ty(event@)),
            (junco_core::compile::registry_names(history_transaction(after).before.fields) + event@.dom()).len()
                <= store_of(before).capacity_spec(),
        ensures !(result matches Err(e) && junco_core::spec::semantics::input_error(e)),
    {}

    pub proof fn lemma_state_frame_transitive(before: History, middle: History, after: History)
        requires state_frame(before, middle), state_frame(middle, after),
        ensures state_frame(before, after),
    {}

    pub proof fn lemma_history_frame_facts(before: History, after: History)
        ensures state_frame(before, before), owner_frame(before, before),
            owner_frame(before, after) ==> store_of(before) == store_of(after),
            state_frame(before, after) ==> evicted(after) == evicted(before),
            state_frame(before, after) ==> raw_events(before) == raw_events(after),
            history_wf(before) ==> store_spec::store_wf(*store_of(before)),
    {}

    pub closed spec fn checkpoint_owned(history: History, checkpoint: Checkpoint) -> bool {
        checkpoint.store_id == store_spec::store_id(*history.store) && checkpoint.history == history.numeric.id
    }
    pub open(super) spec fn checkpoint_len(checkpoint: Checkpoint) -> u128 { checkpoint.len }

    /// Signed index in the current window: a negative target has already been evicted.
    pub open spec fn checkpoint_target(history: History, checkpoint: Checkpoint) -> int {
        checkpoint_len(checkpoint) - evicted(history)
    }

    pub proof fn lemma_rollback_result(before: History, after: History, checkpoint: Checkpoint,
        result: Result<(), HistoryError>)
        requires history_wf(after), rollback_result(before, after, checkpoint, result),
        ensures owner_frame(before, after), store_of(before) == store_of(after),
            history_transaction(after) == history_transaction(before),
            evicted(after) == evicted(before), raw_events(after).is_prefix_of(raw_events(before)),
            result is Err ==> state_frame(before, after),
            !checkpoint_owned(before, checkpoint) ==> result == Err(HistoryError::WrongCheckpointOwner),
            checkpoint_owned(before, checkpoint) && checkpoint_target(before, checkpoint) < 0
                ==> result == Err(HistoryError::CheckpointEvicted),
            checkpoint_owned(before, checkpoint) && checkpoint_target(before, checkpoint) > raw_events(before).len()
                ==> result == Err(HistoryError::CheckpointBeyondHistory),
            checkpoint_owned(before, checkpoint) && 0 <= checkpoint_target(before, checkpoint) <= raw_events(before).len()
                ==> truncate_result(before, after, checkpoint_target(before, checkpoint) as usize, result),
            checkpoint_owned(before, checkpoint) && checkpoint_target(before, checkpoint) == raw_events(before).len()
                ==> result == Ok(()) && state_frame(before, after),
            checkpoint_owned(before, checkpoint) && 0 <= checkpoint_target(before, checkpoint) < raw_events(before).len()
                && before.spec_numeric().spec_revision() == u64::MAX
                ==> result == Err(HistoryError::RevisionExhausted) && state_frame(before, after),
            checkpoint_owned(before, checkpoint) && 0 <= checkpoint_target(before, checkpoint) < raw_events(before).len()
                && before.spec_numeric().spec_revision() < u64::MAX
                ==> result == Ok(()) && raw_events(after) == raw_events(before).take(checkpoint_target(before, checkpoint))
                    && stored_events(after.spec_numeric()) == stored_events(before.spec_numeric()).take(checkpoint_target(before, checkpoint))
                    && after.spec_numeric().spec_revision() == before.spec_numeric().spec_revision() + 1,
    {
        let target = checkpoint_target(before, checkpoint);
        if checkpoint_owned(before, checkpoint) && 0 <= target <= raw_events(before).len() {
            vstd::std_specs::vec::axiom_spec_len(&before.events);
            assert(target as usize == target);
            lemma_truncate_result(before, after, target as usize, result);
        }
        assert(raw_events(after) =~= raw_events(before).take(raw_events(after).len() as int));
    }

    pub open(super) spec fn truncate_result(
        before: History, after: History, len: usize, result: Result<(), HistoryError>,
    ) -> bool {
        history_wf(before) && history_wf(after) && owner_frame(before, after) && after.transaction@ == before.transaction@
        && stored_truncate_result(before.numeric, after.numeric, len, result)
        && if result is Err || len >= before.events@.len() {
            state_frame(before, after)
        } else {
            after.events@ == before.events@.take(len as int)
        }
    }

    pub proof fn lemma_truncate_result(before: History, after: History, len: usize,
        result: Result<(), HistoryError>)
        requires truncate_result(before, after, len, result),
        ensures history_wf(after), owner_frame(before, after), store_of(before) == store_of(after),
            history_transaction(after) == history_transaction(before),
            evicted(after) == evicted(before),
            stored_truncate_result(*before.spec_numeric(), *after.spec_numeric(), len, result),
            result is Err ==> state_frame(before, after),
            len >= raw_events(before).len() ==> result == Ok(()) && state_frame(before, after),
            len < raw_events(before).len() && before.spec_numeric().spec_revision() == u64::MAX
                ==> result == Err(HistoryError::RevisionExhausted) && state_frame(before, after),
            len < raw_events(before).len() && before.spec_numeric().spec_revision() < u64::MAX
                ==> result == Ok(()) && raw_events(after) == raw_events(before).take(len as int)
                    && stored_events(after.spec_numeric()) == stored_events(before.spec_numeric()).take(len as int)
                    && after.spec_numeric().spec_revision() == before.spec_numeric().spec_revision() + 1,
    {
        reveal(History::spec_numeric);
        reveal(StoredHistory::spec_revision);
        reveal(history_wf);
        lemma_stored_truncate_result_facts(before.numeric, after.numeric, len, result);
    }

    /// Cloning preserves ordered rows, not their backing allocations.
    pub open spec fn same_rows(a: Seq<Record>, b: Seq<Record>) -> bool {
        a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).field_seq() == b[i].field_seq()
    }

    pub open(super) spec fn clone_result(before: History, after: History) -> bool {
        history_wf(after) && after.store == before.store && after.numeric.id > before.numeric.id
        && same_rows(after.events@, before.events@) && after.numeric.events@ == before.numeric.events@
        && after.numeric.revision == 0 && evicted(after) == 0 && after.transaction@ == before.transaction@
    }

    pub proof fn lemma_clone_raw_word(before: History, after: History)
        requires clone_result(before, after),
        ensures raw_word(after) == raw_word(before), after.spec_id() != before.spec_id(),
    {
        assert(raw_word(after) =~= raw_word(before)) by {
            assert forall|i: int| 0 <= i < raw_word(after).len() implies
                #[trigger] raw_word(after)[i] == raw_word(before)[i] by {
                assert(after.events@[i].field_seq() == before.events@[i].field_seq());
            }
        }
    }

    pub(crate) proof fn lemma_foreign_store_checkpoint(
        source: History, target: History, checkpoint: Checkpoint,
        tracked source_receipt: &crate::record::StoreIdReceipt,
        tracked target_receipt: &crate::record::StoreIdReceipt,
    )
        requires history_wf(source), history_wf(target), checkpoint_matches(source, checkpoint),
            source_receipt.id() == target_receipt.id(),
            source_receipt.id() == source.store.store_id_receipt@.id(),
            source_receipt.key() == store_spec::store_id(*source.store),
            target_receipt.key() == store_spec::store_id(*target.store),
            source_receipt.value() == store_spec::registry_id(&*source.store),
            target_receipt.value() == store_spec::registry_id(&*target.store),
            store_spec::registry_id(&*source.store) != store_spec::registry_id(&*target.store),
        ensures checkpoint.store_id != store_spec::store_id(*target.store),
    {
        store_spec::lemma_store_receipts_distinct(
            store_spec::registry_id(&*source.store), store_spec::registry_id(&*target.store),
            source_receipt, target_receipt,
        );
    }

    pub(crate) fn independently_constructed_foreign_rollback_client()
        -> (result: Result<(History, Ghost<History>, Result<(), HistoryError>), HistoryError>)
        ensures result matches Ok((target, before, rollback)) ==> history_wf(target)
            && state_frame(before@, target)
            && rollback == Err(HistoryError::WrongCheckpointOwner),
    {
        let mut source_store = Store::new(1)?;
        let target_store = Store::new(1)?;
        let ghost initial = source_store;
        proof {
            store_spec::lemma_registry_births_distinct(
                source_store.registry_birth.borrow_mut(), target_store.registry_birth.borrow(),
            );
            assert(source_store == initial);
            store_spec::lemma_store_receipts_distinct(
                source_store.history_registry@, target_store.history_registry@,
                source_store.store_id_receipt.borrow(), target_store.store_id_receipt.borrow(),
            );
            assert(store_spec::store_wf(source_store));
            assert(store_spec::store_wf(target_store));
            assert(source_store.history_registry@ != target_store.history_registry@);
            assert(store_spec::store_id(source_store) != store_spec::store_id(target_store));
        }
        let source_store = Arc::new(source_store);
        let target_store = Arc::new(target_store);
        let source = History::new(source_store)?;
        let mut target = History::new(target_store)?;
        let checkpoint = source.checkpoint();
        proof {
            lemma_foreign_store_checkpoint(
                source, target, checkpoint,
                source.store.store_id_receipt_ref(), target.store.store_id_receipt_ref(),
            );
        }
        let ghost before = target;
        let rollback = target.rollback(checkpoint);
        proof {
            assert(rollback == Err(HistoryError::WrongCheckpointOwner));
            assert(state_frame(before, target));
        }
        Ok((target, Ghost(before), rollback))
    }

    pub(crate) fn byte_record_history_key_client<L: Limits>(
        store: Arc<Store>, limits: &mut L, world: &mut ObservationWorld,
    ) -> (result: Result<(crate::store::HistoryHandle, History), HistoryError>)
        requires store_spec::store_wf(*store),
        ensures result matches Ok((byte, record)) ==> crate::store::verify::handle_wf(byte)
            && history_wf(record)
            && crate::store::verify::handle_index(byte) != record.spec_id(),
    {
        let owner = store.numeric_store();
        let byte = owner.new_history(limits, world)?;
        let record = History::new(store)?;
        proof {
            let tracked byte_receipt = byte.history_key_receipt_ref();
            let tracked record_receipt = record.history_key_receipt_ref();
            let tracked mut duplicate = byte_receipt.duplicate();
            duplicate.intersection_agrees(record_receipt);
            assert(byte_receipt.value() != record_receipt.value());
            assert(crate::store::verify::handle_index(byte) != record.spec_id());
        }
        Ok((byte, record))
    }

    pub(crate) fn same_store_fork_receipt_client(source: &History)
        -> (result: Result<History, HistoryError>)
        requires history_wf(*source),
        ensures result matches Ok(fork) ==> clone_result(*source, fork)
            && fork.global_registration@.id() == source.global_registration@.id()
            && fork.global_registration@.key() != source.global_registration@.key(),
    {
        let fork = source.try_clone()?;
        proof {
            let tracked source_receipt = source.history_key_receipt_ref();
            let tracked fork_receipt = fork.history_key_receipt_ref();
            assert(source_receipt.id() == fork_receipt.id());
            assert(source_receipt.key() < fork_receipt.key());
        }
        Ok(fork)
    }

    pub proof fn lemma_correspondence_extends(
        raw: Seq<Record>, numeric: Seq<Event>, before: store_spec::Snapshot, after: store_spec::Snapshot,
    )
        requires correspondence(raw, numeric, before), store_spec::snapshot_extends(before, after),
            store_spec::snapshot_wf(before, before.book.len()), store_spec::snapshot_wf(after, before.book.len()),
        ensures correspondence(raw, numeric, after),
    {
        lemma_registry_monotone(before.fields, after.fields, before.book.len());
        assert forall|i: int| 0 <= i < raw.len() implies committed_row(after, raw[i], numeric[i]) by {
            assert(committed_row(before, raw[i], numeric[i]));
            record_language::lemma_record_extends(before.fields, after.fields, before.book, after.book, raw[i]@, store_spec::numeric_values(numeric[i]));
        }
    }

    pub open spec fn numeric_word(history: History) -> Seq<Seq<u64>> {
        stored_events(history.spec_numeric()).map_values(|event: Event| store_spec::numeric_values(event))
    }

    pub proof fn lemma_history_word(history: History, snapshot: store_spec::Snapshot)
        requires history_wf(history), store_spec::snapshot_extends(history_snapshot(history), snapshot),
            store_spec::snapshot_wf(snapshot, store_of(history).capacity_spec()),
        ensures record_language::word_encoded(snapshot.fields, snapshot.book, raw_word(history), numeric_word(history)),
            junco_core::verify::encoding::word_representation(numeric_word(history), (*history.spec_numeric())@.events),
    {
        lemma_correspondence_extends(history.events@, history.numeric.events@, history_snapshot(history), snapshot);
        super::lemma_stored_history_view(history.numeric);
        let word = numeric_word(history);
        assert forall|i: int| 0 <= i < word.len() implies
            record_language::record_encoded(snapshot.fields, snapshot.book, raw_word(history)[i], #[trigger] word[i]) by {
            assert(committed_row(snapshot, history.events@[i], history.numeric.events@[i]));
        }
        assert forall|i: int| 0 <= i < word.len() implies junco_core::verify::encoding::event_representation(
            #[trigger] word[i], history.numeric@.events[i]) by {
            let numeric = history.numeric.events@[i];
            assert forall|j: int| 0 <= j < word[i].len() implies numeric@[j] == (#[trigger] word[i][j]) as nat by {
                assert(numeric@[j] == numeric.slots@[j] as nat);
            }
        }
    }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use crate::store::HistoryStore;
    use junco_core::limits::{LimitError, Unmetered};

    struct FailMemory {
        observations: usize,
        fail_at: usize,
    }

    impl Limits for FailMemory {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            self.observations = self.observations.saturating_add(1);
            if self.observations == self.fail_at {
                Err(LimitError::MemoryLimitExceeded { usage: 1, limit: 0 })
            } else {
                Ok(())
            }
        }
    }

    fn fresh_key() -> usize {
        HistoryStore::new(3)
            .allocate_history_after(0, Ghost::assume_new(), Tracked::assume_new())
            .unwrap()
            .0
    }

    fn event() -> Event {
        let store = HistoryStore::new(3);
        let mut slots = [0; 3];
        for (index, bytes) in [b"alice".as_slice(), b"edit".as_slice(), b"doc".as_slice()]
            .into_iter()
            .enumerate()
        {
            slots[index] = store
                .intern(
                    history_syntax::Component::new(index),
                    bytes,
                    &mut Unmetered,
                    &mut ObservationWorld,
                )
                .unwrap();
        }
        Event::from_encoded(&slots)
    }

    #[test]
    fn append_memory_failures_preserve_sequence_and_revision() {
        let event = event();
        let mut stored = StoredHistory::new(fresh_key());
        stored
            .append_events(&[event], &mut Unmetered, &mut ObservationWorld)
            .unwrap();
        for fail_at in [1, 2] {
            let mut limits = FailMemory {
                observations: 0,
                fail_at,
            };
            assert!(matches!(
                stored.append_events(&[event, event], &mut limits, &mut ObservationWorld),
                Err(HistoryError::Limit(_))
            ));
            assert_eq!(stored.events, [event]);
            assert_eq!(stored.len(), 1);
            assert_eq!(stored.revision(), 0);
        }
        stored
            .append_events(&[event], &mut Unmetered, &mut ObservationWorld)
            .unwrap();
        assert_eq!(stored.events, [event, event]);
        assert_eq!(stored.revision(), 0);
    }

    #[test]
    fn truncate_revision_exhaustion_fails_before_mutation() {
        let event = event();
        let mut stored = StoredHistory::new(fresh_key());
        stored
            .append_events(&[event, event], &mut Unmetered, &mut ObservationWorld)
            .unwrap();
        stored.revision = u64::MAX;
        assert!(matches!(
            stored.truncate_events(1),
            Err(HistoryError::RevisionExhausted)
        ));
        assert_eq!(stored.events, [event, event]);
        assert_eq!(stored.revision(), u64::MAX);
        stored.truncate_events(2).unwrap();
        stored.truncate_events(3).unwrap();
        assert_eq!(stored.events, [event, event]);
        assert_eq!(stored.revision(), u64::MAX);
    }
}

#[cfg(test)]
mod record_tests {
    use super::*;
    use core::time::Duration;
    use junco_core::limits::{LimitError, Unmetered};
    use junco_core::observation::fail_reservations_after;

    use history_syntax::{Ty, Value};

    fn read(actor: i64) -> Record {
        Record::new([("actor", Value::int(actor)), ("path", Value::str("/doc"))])
    }

    fn store() -> Arc<Store> {
        Arc::new(Store::new(3).unwrap())
    }

    fn assert_unchanged(history: &History, raw: &[Record], numeric: &[Event], revision: u64) {
        assert_eq!(history.as_slice(), raw);
        assert_eq!(history.numeric.events, numeric);
        assert_eq!(history.numeric.revision, revision);
    }

    #[test]
    fn clone_is_an_equal_new_owner_at_revision_zero() {
        let store = store();
        let mut original =
            History::from_events(store.clone(), [read(1), read(2), read(3)]).unwrap();
        original.truncate(2).unwrap();
        assert_eq!(original.numeric.revision, 1);

        let clone = original.try_clone().unwrap();
        assert_eq!(clone, original);
        assert_ne!(clone.id(), original.id());
        assert_eq!(clone.numeric.revision, 0);
        assert_eq!(clone.numeric.events, original.numeric.events);
        assert!(Arc::ptr_eq(clone.store(), original.store()));

        let other_owner = History::from_events(self::store(), original.iter().cloned()).unwrap();
        assert_eq!(other_owner, original);
        assert_eq!(
            alloc::format!("{:?}", clone),
            alloc::format!("{:?}", original)
        );
    }

    #[test]
    fn only_real_shortening_advances_the_revision() {
        let mut history = History::new(store()).unwrap();
        let empty = history.checkpoint();
        history.push(read(1)).unwrap();
        history.push(read(2)).unwrap();
        assert_eq!(history.numeric.revision, 0);

        history.truncate(2).unwrap();
        history.truncate(5).unwrap();
        history.rollback(history.checkpoint()).unwrap();
        assert_eq!(history.numeric.revision, 0);

        history.truncate(1).unwrap();
        assert_eq!(history.numeric.revision, 1);
        assert_eq!(history.as_slice(), [read(1)]);

        history.push(read(3)).unwrap();
        assert_eq!(history.numeric.revision, 1);
        history.rollback(empty).unwrap();
        assert_eq!(history.numeric.revision, 2);
        assert!(history.is_empty());
        assert!(history.numeric.events.is_empty());
    }

    #[test]
    fn byte_and_record_histories_share_one_key_space() {
        use crate::store::HistoryStore;
        let bytes = HistoryStore::new(3);
        let byte_first = bytes
            .new_history(&mut Unmetered, &mut ObservationWorld)
            .unwrap();
        let byte_second = bytes
            .new_history(&mut Unmetered, &mut ObservationWorld)
            .unwrap();
        let view = store();
        let first = History::new(view.clone()).unwrap();
        let second = History::new(view.clone()).unwrap();
        let from_events = History::from_events(view.clone(), [read(1)]).unwrap();
        let fork = from_events.try_clone().unwrap();
        let other_view = History::new(store()).unwrap();
        let other_event =
            History::from_events(store(), [Record::new([("another", Value::int(1))])]).unwrap();
        assert!(Arc::ptr_eq(view.numeric_store(), &bytes));
        assert!(Arc::ptr_eq(other_event.store().numeric_store(), &bytes));
        assert_eq!(
            bytes.history_record(&byte_first).unwrap().read().id(),
            byte_first.index()
        );
        assert_eq!(fork.numeric().id(), fork.id());
        let keys = [
            byte_first.index(),
            byte_second.index(),
            first.id(),
            second.id(),
            from_events.id(),
            fork.id(),
            other_view.id(),
            other_event.id(),
        ];
        let distinct: alloc::collections::BTreeSet<_> = keys.iter().copied().collect();
        assert_eq!(distinct.len(), keys.len());
        assert!(keys.iter().all(|key| *key > 0));
    }

    const MEMORY_FAILURE: LimitError = LimitError::MemoryLimitExceeded { usage: 1, limit: 0 };

    #[derive(Default)]
    struct FailLimits {
        memory_calls: usize,
        fail_memory_at: usize,
    }

    impl Limits for FailLimits {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Err(LimitError::TimeLimitExceeded {
                elapsed: Duration::from_secs(1),
                limit: Duration::ZERO,
            })
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            self.memory_calls = self.memory_calls.saturating_add(1);
            if self.memory_calls == self.fail_memory_at {
                Err(MEMORY_FAILURE)
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn append_reservation_failures_preserve_both_sequences_and_revision() {
        // An already interned record isolates raw and numeric history reservations.
        for successful_reservations in [0, 1] {
            let mut history = History::from_events(store(), [read(1)]).unwrap();
            let numeric = history.numeric.events.clone();
            {
                let _failure = fail_reservations_after(successful_reservations);
                assert!(matches!(
                    history.push(read(1)),
                    Err(HistoryError::AllocationFailed)
                ));
            }
            assert_unchanged(&history, &[read(1)], &numeric, 0);
            history.push(read(2)).unwrap();
            assert_eq!(history.as_slice(), [read(1), read(2)]);
            assert_eq!(history.numeric.events.len(), 2);
            assert_eq!(history.numeric.revision, 0);
        }
    }

    #[test]
    fn append_memory_failures_preserve_both_sequences() {
        let mut history = History::from_events(store(), [read(1)]).unwrap();
        let numeric = history.numeric.events.clone();
        for fail_memory_at in [1, 2] {
            let mut limits = FailLimits {
                memory_calls: 0,
                fail_memory_at,
            };
            assert_eq!(
                history.push_with(read(2), &mut limits, &mut ObservationWorld),
                Err(HistoryError::Limit(MEMORY_FAILURE))
            );
            assert_unchanged(&history, &[read(1)], &numeric, 0);
        }
        history
            .push_with(read(2), &mut FailLimits::default(), &mut ObservationWorld)
            .unwrap();
        assert_eq!(history.as_slice(), [read(1), read(2)]);
    }

    #[test]
    fn clone_failures_never_modify_the_original() {
        let history = History::from_events(store(), [read(1), read(2)]).unwrap();
        let numeric = history.numeric.events.clone();
        for successful_reservations in [0, 1] {
            let _failure = fail_reservations_after(successful_reservations);
            assert!(matches!(
                history.try_clone(),
                Err(HistoryError::AllocationFailed)
            ));
            assert_unchanged(&history, &[read(1), read(2)], &numeric, 0);
        }
        for fail_memory_at in [1, 2] {
            let mut limits = FailLimits {
                memory_calls: 0,
                fail_memory_at,
            };
            assert_eq!(
                history.try_clone_with(&mut limits, &mut ObservationWorld),
                Err(HistoryError::Limit(MEMORY_FAILURE))
            );
            assert_unchanged(&history, &[read(1), read(2)], &numeric, 0);
        }
        let clone = history
            .try_clone_with(&mut FailLimits::default(), &mut ObservationWorld)
            .unwrap();
        assert_unchanged(&clone, &[read(1), read(2)], &numeric, 0);
        assert_unchanged(&history, &[read(1), read(2)], &numeric, 0);
    }

    #[test]
    fn history_mutations_need_no_node_budget() {
        let store = Arc::new(
            Store::with_limits(
                3,
                crate::StoreLimits {
                    rlimit: Some(0),
                    mlimit: None,
                },
            )
            .unwrap(),
        );
        let mut raw: Vec<_> = (0..9).map(read).collect();
        let mut original = History::from_events(store, raw.iter().cloned()).unwrap();
        let mut numeric = original.numeric.events.clone();
        let fork = original.try_clone().unwrap();
        assert_unchanged(&original, &raw, &numeric, 0);
        assert_unchanged(&fork, &raw, &numeric, 0);

        let marker = original.checkpoint();
        original.push(read(0)).unwrap();
        raw.push(read(0));
        numeric.push(numeric[0]);
        assert_unchanged(&original, &raw, &numeric, 0);
        assert_unchanged(&fork, &raw[..9], &numeric[..9], 0);

        original.rollback(marker).unwrap();
        assert_unchanged(&original, &raw[..9], &numeric[..9], 1);
        assert_unchanged(&fork, &raw[..9], &numeric[..9], 0);

        original.truncate(0).unwrap();
        assert_unchanged(&original, &[], &[], 2);
        assert_unchanged(&fork, &raw[..9], &numeric[..9], 0);
    }

    #[test]
    fn invalid_checkpoints_and_revision_exhaustion_fail_before_mutation() {
        let store = store();
        let mut history = History::from_events(store.clone(), [read(1), read(2)]).unwrap();
        let future = history.checkpoint();
        history.truncate(1).unwrap();
        let numeric = history.numeric.events.clone();
        let foreign = History::from_events(store, [read(1), read(2)])
            .unwrap()
            .checkpoint();
        let foreign_store = History::from_events(self::store(), [read(1), read(2)])
            .unwrap()
            .checkpoint();
        for checkpoint in [foreign, foreign_store] {
            assert_eq!(
                history.rollback(checkpoint),
                Err(HistoryError::WrongCheckpointOwner)
            );
            assert_unchanged(&history, &[read(1)], &numeric, 1);
        }
        assert_eq!(
            history.rollback(future),
            Err(HistoryError::CheckpointBeyondHistory)
        );
        assert_unchanged(&history, &[read(1)], &numeric, 1);

        history.numeric.revision = u64::MAX;
        assert_eq!(history.truncate(0), Err(HistoryError::RevisionExhausted));
        assert_unchanged(&history, &[read(1)], &numeric, u64::MAX);
        history.truncate(1).unwrap();
        history.truncate(usize::MAX).unwrap();
        history.rollback(history.checkpoint()).unwrap();
        assert_unchanged(&history, &[read(1)], &numeric, u64::MAX);
        let clone = history.try_clone().unwrap();
        assert_eq!(clone.numeric.revision, 0);
        assert_eq!(clone.numeric.events, numeric);
        assert_ne!(clone.id(), history.id());
    }

    #[test]
    fn fork_retains_sparse_rows_after_rollback_and_registry_growth() {
        let store = store();
        let mut history = History::from_events(store.clone(), [read(1)]).unwrap();
        let fork = history.try_clone().unwrap();
        let original = fork.numeric().as_slice().to_vec();
        assert_eq!(original[0].component(2), 0);
        history.truncate(0).unwrap();
        history
            .push(Record::new([("extra", Value::int(9))]))
            .unwrap();
        assert_eq!(fork.as_slice(), [read(1)]);
        assert_eq!(fork.numeric().as_slice(), original);
        let row = history.numeric().as_slice()[0];
        assert_eq!((row.component(0), row.component(1)), (0, 0));
        assert_ne!(row.component(2), 0);
        assert_eq!(
            history.rollback(fork.checkpoint()),
            Err(HistoryError::WrongCheckpointOwner)
        );
        assert_eq!(history.len(), 1);
        assert_eq!(history.numeric().revision(), 1);
        assert_eq!(store.fields().len(), 3);
    }

    #[test]
    fn shared_store_reports_first_conflict_and_keeps_rejected_prefix() {
        let store = store();
        let mut history = History::new(store.clone()).unwrap();
        let marker = history.checkpoint();
        let mut other =
            History::from_events(store.clone(), [Record::new([("b", Value::int(1))])]).unwrap();
        other.truncate(0).unwrap();
        let conflict = Record::new([
            ("a", Value::int(1)),
            ("b", Value::str("two")),
            ("c", Value::int(3)),
            ("c", Value::int(4)),
        ]);
        assert_eq!(
            history.push(conflict),
            Err(HistoryError::FieldType {
                field: "b".into(),
                expected: Ty::Int,
                found: Ty::Str,
            })
        );
        assert_unchanged(&history, &[], &[], 0);
        history.rollback(marker).unwrap();
        assert_eq!(
            store.fields(),
            [("b".into(), Some(Ty::Int)), ("a".into(), Some(Ty::Int))]
        );
    }

    #[test]
    fn prepared_rows_reject_foreign_coordinate_mappings() {
        let source = History::from_events(store(), [Record::new([("x", Value::int(0))])]).unwrap();
        let mut target =
            History::from_events(store(), [Record::new([("y", Value::int(0))])]).unwrap();
        let candidate = Record::new([("x", Value::int(7))]);
        let prepared = source
            .prepare_observed(
                &candidate,
                &mut Unmetered,
                &mut ObservationWorld,
                Ghost::assume_new(),
            )
            .0
            .unwrap();
        assert_ne!(prepared.numeric().component(0), 0);
        let numeric = target.numeric().as_slice().to_vec();
        assert_eq!(
            target.push_prepared(prepared, &mut Unmetered, &mut ObservationWorld),
            Err(HistoryError::WrongHistoryOwner)
        );
        assert_unchanged(&target, &[Record::new([("y", Value::int(0))])], &numeric, 0);
        assert_eq!(target.store().fields(), [("y".into(), Some(Ty::Int))]);
    }

    #[test]
    fn eviction_counter_boundaries_fail_before_committing() {
        let store = Arc::new(
            Store::with_limits(
                1,
                crate::StoreLimits {
                    mlimit: Some(1),
                    rlimit: None,
                },
            )
            .unwrap(),
        );
        let row = Record::new([] as [(&str, Value); 0]);
        let mut history = History::from_events(store.clone(), [row.clone()]).unwrap();
        let bytes = store.history_bytes();
        for (start, revision) in [(usize::MAX, 0), (0, u64::MAX)] {
            history.numeric.evicted = start;
            history.numeric.revision = revision;
            let marker = history.checkpoint();
            assert_eq!(marker.len, start as u128 + 1);
            assert_eq!(
                history.push(row.clone()),
                Err(HistoryError::RevisionExhausted)
            );
            assert_eq!(history.checkpoint(), marker);
            assert_eq!(history.numeric.revision, revision);
            assert_eq!(history.as_slice(), core::slice::from_ref(&row));
            assert_eq!(store.history_bytes(), bytes);
            history.rollback(marker).unwrap();
        }
    }

    #[test]
    fn prepared_commit_is_failure_atomic_and_uses_the_checked_row() {
        let mut history = History::new(store()).unwrap();
        let candidate = read(3);
        for fail_at in [1, 2] {
            let prepared = history
                .prepare_observed(
                    &candidate,
                    &mut Unmetered,
                    &mut ObservationWorld,
                    Ghost::assume_new(),
                )
                .0
                .unwrap();
            let mut limits = FailLimits {
                memory_calls: 0,
                fail_memory_at: fail_at,
            };
            assert_eq!(
                history.push_prepared(prepared, &mut limits, &mut ObservationWorld),
                Err(HistoryError::Limit(MEMORY_FAILURE))
            );
            assert_unchanged(&history, &[], &[], 0);
        }
        let prepared = history
            .prepare_observed(
                &candidate,
                &mut Unmetered,
                &mut ObservationWorld,
                Ghost::assume_new(),
            )
            .0
            .unwrap();
        let numeric = prepared.numeric();
        history
            .push_prepared(prepared, &mut FailLimits::default(), &mut ObservationWorld)
            .unwrap();
        assert_unchanged(&history, &[candidate], &[numeric], 0);
    }
}

#[cfg(test)]
mod arity_tests {
    use super::*;
    use crate::store::HistoryStore;
    use alloc::collections::BTreeSet;
    use junco_core::limits::Unmetered;

    #[test]
    fn history_keys_do_not_alias_across_store_capacities() {
        let mut keys = BTreeSet::new();
        for arity in 1..=history_syntax::MAX_ARITY {
            let store = HistoryStore::new(arity);
            let history = store
                .new_history(&mut Unmetered, &mut ObservationWorld)
                .unwrap();
            assert!(keys.insert(history.index()));
        }
        let row = Record::new([("a", history_syntax::Value::int(1))]);
        let pair = History::from_events(Arc::new(Store::new(2).unwrap()), [row.clone()]).unwrap();
        let quartet = History::from_events(Arc::new(Store::new(4).unwrap()), [row]).unwrap();
        assert!(keys.insert(pair.id()));
        assert!(keys.insert(quartet.id()));
        assert_eq!(pair.numeric.events[0].arity(), 2);
        assert_eq!(quartet.numeric.events[0].arity(), 4);
    }
}

//! Named fields have stable coordinates and first-use types within one store.
//! Each mutation publishes its actual lock-entry and exit snapshots, even on failure.

mod bytes;
pub mod fields;

use crate::limits::{LimitState, Metered};
use crate::store::{Event as NumericEvent, HistoryStore};
use alloc::{string::String, sync::Arc, vec::Vec};
use bytes::{BorrowedEncoder, ByteBook};
pub use fields::FieldRegistry;
use history_syntax::{MAX_ARITY, Record, Rule, RuleMode, Ty};
use junco_core::compile::lower_flat;
#[cfg(verus_keep_ghost)]
use junco_core::compile::{FieldResolver, FlatEncoder};
use junco_core::errors::{CompileError, HistoryError};
use junco_core::flat::FlatPair;
use junco_core::limits::Limits;
use junco_core::observation::ObservationWorld;
#[cfg(verus_keep_ghost)]
use junco_core::verify::history_assumptions::{arc_identity, reference_identity};
#[cfg(verus_keep_ghost)]
use junco_core::{
    compile as coord,
    spec::semantics as dsl,
    verify::{encoding, flatten as named, record_language as language},
};
#[cfg(feature = "std")]
use parking_lot::Mutex;
#[cfg(not(feature = "std"))]
use spin::Mutex;
#[cfg(verus_keep_ghost)]
use verify::*;
use verify::{Snapshot, Transaction};
use vstd::prelude::*;
pub type HistoryRegistration =
    vstd::resource::map::GhostPersistentPointsTo<usize, vstd::resource::Loc>;
pub(crate) type RegistryBirth = vstd::resource::map::GhostPointsTo<usize, vstd::resource::Loc>;
pub(crate) type StoreIdReceipt =
    vstd::resource::map::GhostPersistentPointsTo<u64, vstd::resource::Loc>;
#[cfg(verus_keep_ghost)]
pub(crate) type StoreIdAuth = vstd::resource::map::GhostMapAuth<u64, vstd::resource::Loc>;

// One process allocator, including on targets without AtomicU64.
#[verus_verify]
static STORE_IDS: NativeStoreIds = NativeStoreIds::new();

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::std_specs::vec::group_vec_axioms};


/// Checked arithmetic for the process store-ID allocator.
fn checked_successor(last: u64, domain: &'static str) -> (result: Result<u64, HistoryError>)
    ensures match result {
        Ok(id) => last < u64::MAX && id == last + 1 && id > 0,
        Err(error) => last == u64::MAX && error == HistoryError::IdExhausted { domain },
    },
{
    match last.checked_add(1) {
        Some(id) => Ok(id),
        None => Err(HistoryError::IdExhausted { domain }),
    }
}

// Checked payload of the live process store-ID authority.
pub(crate) struct StoreIdState {
    pub(crate) last: u64,
    #[cfg(verus_keep_ghost)]
    pub(crate) issued: Tracked<StoreIdAuth>,
}

impl StoreIdState {
    pub(crate) const fn new() -> (result: Self)
        ensures store_id_state_wf(result), result.last == 0,
            (result.issued@)@ == Map::<u64, vstd::resource::Loc>::empty(),
    {
        let tracked issued = empty_store_id_authority();
        Self { last: 0, #[cfg(verus_keep_ghost)] issued: Tracked(issued) }
    }
}

pub(crate) fn issue_store_id(state: &mut StoreIdState,
    Ghost(registry): Ghost<vstd::resource::Loc>)
    -> (result: Result<(u64, Tracked<StoreIdReceipt>), HistoryError>)
    requires store_id_state_wf(*old(state)),
    ensures store_id_issue_result(*old(state), *final(state), registry, result),
{
    let ghost before = (state.issued@)@;
    let id = match checked_successor(state.last, "store") {
        Ok(id) => id,
        Err(_) => return Err(HistoryError::IdExhausted { domain: "store" }),
    };
    proof { assert(!before.contains_key(id)); }
    let tracked receipt = state.issued.borrow_mut().insert(id, registry).persist();
    state.last = id;
    proof {
        assert forall|key: u64| #[trigger] (state.issued@)@.contains_key(key)
            <==> 0 < key <= state.last by {
            if key != id { assert((state.issued@)@.contains_key(key) == before.contains_key(key)); }
        }
        assert(before <= (state.issued@)@);
    }
    Ok((id, Tracked(receipt)))
}

// Only const mutex installation and lock/callback fidelity remain native leaves.
#[verifier::external_body]
pub(crate) struct NativeStoreIds {
    pub(crate) inner: spin::Mutex<StoreIdState>,
}

impl NativeStoreIds {
    #[verifier::external_body]
    pub(crate) const fn new() -> (result: Self)
        ensures store_ids_mutex_valid(result),
    {
        Self { inner: spin::Mutex::new(StoreIdState::new()) }
    }

    #[verifier::external_body]
    pub(crate) fn with_state<R, Context, F: FnOnce(&mut StoreIdState, Context) -> R>(
        &self, context: Context, operation: F) -> (result: R)
        requires store_ids_mutex_valid(*self),
            forall|borrow: &mut StoreIdState|
                store_id_state_acquired(mut_ref_current(borrow), *self)
                ==> call_requires(operation, (borrow, context)),
            forall|borrow: &mut StoreIdState, output: R|
                store_id_state_acquired(mut_ref_current(borrow), *self)
                    && call_ensures(operation, (borrow, context), output)
                ==> store_id_state_frame(mut_ref_current(borrow), mut_ref_future(borrow)),
        ensures exists|borrow: &mut StoreIdState|
            store_id_state_acquired(mut_ref_current(borrow), *self)
                && store_id_state_frame(mut_ref_current(borrow), mut_ref_future(borrow))
                && call_ensures(operation, (borrow, context), result),
    {
        let mut state = self.inner.lock();
        operation(&mut state, context)
    }
}

struct State {
    fields: FieldRegistry,
    bytes: ByteBook,
    next_history: usize,
    #[cfg(verus_keep_ghost)]
    owner: Ghost<u64>,
    #[cfg(verus_keep_ghost)]
    history_resources: Tracked<vstd::resource::map::GhostMapAuth<usize, vstd::resource::Loc>>,
    #[cfg(verus_keep_ghost)]
    latest_history: Tracked<Option<crate::store::HistoryKeyReceipt>>,
}

impl State {
    spec fn snapshot(&self) -> Snapshot {
        Snapshot { fields: self.fields.fields(), book: self.bytes.maps() }
    }

    fn new(capacity: usize, Ghost(owner): Ghost<u64>,
        Tracked(authority): Tracked<vstd::resource::map::GhostMapAuth<usize, vstd::resource::Loc>>)
        -> (out: Self)
        requires 1 <= capacity <= MAX_ARITY, authority@ == map![0usize => authority.id()],
        ensures state_wf(out), out.fields.capacity_spec() == capacity,
            out.owner@ == owner, out.history_resources@ == authority,
            out.snapshot() == empty_snapshot(capacity as nat),
    {
        Self {
            fields: FieldRegistry::new(capacity), bytes: ByteBook::new(capacity), next_history: 1,
            #[cfg(verus_keep_ghost)] owner: Ghost(owner),
            #[cfg(verus_keep_ghost)] history_resources: Tracked(authority),
            #[cfg(verus_keep_ghost)] latest_history: Tracked(None),
        }
    }

    // The local frontier is registration bookkeeping; the process store is the allocation authority.
    fn allocate_history_id(&mut self, numeric_store: &HistoryStore,
        Ghost(location): Ghost<vstd::resource::Loc>)
        -> (result: Result<(usize, Tracked<crate::store::HistoryKeyReceipt>), HistoryError>)
        requires registrations_wf(*old(self)), crate::store::verify::numeric_store_wf(*numeric_store),
        ensures same_payload(*old(self), *final(self)), registrations_wf(*final(self)),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "history" }),
            final(self).history_resources@ == old(self).history_resources@,
            match result {
                Ok((id, receipt)) => old(self).next_history <= id && 0 < id < usize::MAX
                    && final(self).next_history == id + 1
                    && receipt@.id() == crate::store::verify::history_authority()
                    && receipt@.key() == id
                    && receipt@.value() == (crate::store::HistoryIssuer::Record {
                        store: old(self).history_resources@.id(), lifecycle: location }),
                Err(_) => final(self).next_history == old(self).next_history,
            },
    {
        let frontier = self.next_history;
        if frontier == usize::MAX {
            return Err(HistoryError::IdExhausted { domain: "history" });
        }
        let last = match frontier.checked_sub(1) {
            Some(last) => last,
            None => return Err(HistoryError::invariant("history frontier is zero")),
        };
        let tracked prior = match self.latest_history.borrow() {
            Some(receipt) => Some(receipt), None => None,
        };
        let (id, receipt) = numeric_store.allocate_history_after(last,
            Ghost(crate::store::HistoryIssuer::Record {
                store: self.history_resources@.id(), lifecycle: location }), Tracked(prior))?;
        let next = match id.checked_add(1) {
            Some(next) => next,
            None => return Err(HistoryError::IdExhausted { domain: "history" }),
        };
        self.next_history = next;
        proof {
            *self.latest_history.borrow_mut() = Some(receipt.borrow().duplicate());
            assert forall|key: usize| (self.history_resources@)@.contains_key(key)
                implies key < self.next_history by {
                assert(key < frontier);
            }
        }
        Ok((id, receipt))
    }

    fn allocate_history_id_for_resource(&mut self, numeric_store: &HistoryStore,
        Ghost(location): Ghost<vstd::resource::Loc>,
        Tracked(prior): Tracked<Option<&HistoryRegistration>>)
        -> (result: Result<(usize, Tracked<HistoryRegistration>, Tracked<crate::store::HistoryKeyReceipt>), HistoryError>)
        requires registrations_wf(*old(self)), crate::store::verify::numeric_store_wf(*numeric_store),
            match prior { Some(registration) => registration.id() == old(self).history_resources@.id(), None => true },
        ensures registrations_wf(*final(self)), same_payload(*old(self), *final(self)),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "history" }),
            final(self).history_resources@.id() == old(self).history_resources@.id(),
            (old(self).history_resources@)@.submap_of((final(self).history_resources@)@),
            match result {
                Ok((id, registration, receipt)) => 0 < id < usize::MAX && old(self).next_history <= id
                    && final(self).next_history == id + 1
                    && (final(self).history_resources@)@ == (old(self).history_resources@)@.insert(id, location)
                    && registration@.id() == old(self).history_resources@.id()
                    && registration@.key() == id && registration@.value() == location
                    && receipt@.id() == crate::store::verify::history_authority()
                    && receipt@.key() == id
                    && receipt@.value() == (crate::store::HistoryIssuer::Record {
                        store: old(self).history_resources@.id(), lifecycle: location })
                    && match prior { Some(previous) => previous.key() < id, None => true },
                Err(_) => final(self).next_history == old(self).next_history
                    && final(self).history_resources@ == old(self).history_resources@,
            },
    {
        let ghost resources = (self.history_resources@)@;
        let ghost frontier = self.next_history;
        proof {
            if let Some(previous) = prior {
                previous.agree(self.history_resources.borrow());
            }
        }
        let (id, receipt) = self.allocate_history_id(numeric_store, Ghost(location))?;
        proof { assert(!resources.contains_key(id)); }
        let tracked registration = self.history_resources.borrow_mut().insert(id, location).persist();
        proof {
            assert forall|previous: usize| (self.history_resources@)@.contains_key(previous)
                implies previous < self.next_history by {
                if previous != id { assert(resources.contains_key(previous)); }
            }
        }
        Ok((id, Tracked(registration), receipt))
    }
}

// Only installing the native mutex and invoking its callback under the guard are trusted.
#[verifier::external_body]
pub(crate) struct NativeRegistry { inner: Mutex<State> }

impl NativeRegistry {
    #[verifier::external_body]
    fn new(state: State, Tracked(birth): Tracked<&RegistryBirth>) -> (out: Self)
        requires state_wf(state), birth.id() == state.history_resources@.id(),
            birth.key() == 0, birth.value() == birth.id(),
        ensures mutex_valid(out, state.owner@, birth.id(), state.fields.capacity_spec()),
            snapshot_published(birth.id(), state.snapshot()),
    { Self { inner: Mutex::new(state) } }

    #[allow(clippy::too_many_arguments, reason = "five arguments are erased registry and snapshot witnesses")]
    #[verifier::external_body]
    fn with_state<C, R, F: FnOnce(&mut State, C) -> R>(&self,
        Ghost(owner): Ghost<u64>, Ghost(registry): Ghost<vstd::resource::Loc>,
        Ghost(cap): Ghost<nat>, Ghost(first): Ghost<Snapshot>, Ghost(second): Ghost<Snapshot>,
        context: C, operation: F) -> (out: R)
        requires mutex_valid(*self, owner, registry, cap),
            snapshot_published(registry, first), snapshot_published(registry, second),
            forall|s: &mut State| acquired(mut_ref_current(s), owner, registry, cap, first, second)
                ==> call_requires(operation, (s, context)),
            forall|s: &mut State, r: R| acquired(mut_ref_current(s), owner, registry, cap, first, second)
                && call_ensures(operation, (s, context), r) ==> publication_frame(mut_ref_current(s), mut_ref_future(s)),
        ensures exists|s: &mut State| acquired(mut_ref_current(s), owner, registry, cap, first, second)
            && call_ensures(operation, (s, context), out) && publication_frame(mut_ref_current(s), mut_ref_future(s))
            && snapshot_published(registry, mut_ref_future(s).snapshot()),
    {
        let mut state = self.inner.lock();
        operation(&mut state, context)
    }
}

/// Resource limits for this store. `None` leaves that resource unlimited.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StoreLimits {
    /// Accounted memory in bytes, shared by graph allocations and retained history.
    pub mlimit: Option<usize>,
    /// Per-rule compilation credits, or atomic test evaluations per rule and history event.
    /// Cached successors cost only the predicate visits needed to find them.
    pub rlimit: Option<u64>,
}

/// A field registry and history owner over the shared byte store of this capacity.
/// Sharing this store also shares the first-use type of every registered field.
pub struct Store {
    pub(crate) id: u64,
    pub(crate) registry: NativeRegistry,
    pub(crate) numeric_store: Arc<HistoryStore>,
    pub(crate) limits: Arc<LimitState>,
    #[cfg(verus_keep_ghost)]
    pub(crate) history_registry: Ghost<vstd::resource::Loc>,
    #[cfg(verus_keep_ghost)]
    pub(crate) store_id_receipt: Tracked<StoreIdReceipt>,
    #[cfg(verus_keep_ghost)]
    pub(crate) registry_birth: Tracked<RegistryBirth>,
}

/// Share the native store allocation without changing its logical contents.
#[doc(hidden)]
#[verifier::external_body]
pub fn share_store(store: &Arc<Store>) -> (result: Arc<Store>)
    ensures result == *store, *result == **store,
        arc_identity(result) == arc_identity(*store), same_store_owner(result, *store),
{
    Arc::clone(store)
}

/// Borrow the referent whose native identity is retained by the Arc.
#[doc(hidden)]
#[verifier::external_body]
pub fn borrow_store(store: &Arc<Store>) -> (result: &Store)
    ensures *result == **store, reference_identity(result) == arc_identity(*store),
{
    store.as_ref()
}

// Verus statics are exec-only; this leaf exposes the one installed mutex reference.
#[verifier::external_body]
fn process_store_ids_ref() -> (result: &'static NativeStoreIds)
    ensures *result == process_store_ids(), store_ids_mutex_valid(*result),
{ &STORE_IDS }

fn allocate_store_id(Ghost(registry): Ghost<vstd::resource::Loc>)
    -> (result: Result<(u64, Tracked<StoreIdReceipt>), HistoryError>)
    ensures result matches Ok((id, receipt)) ==> id > 0
        && receipt@.id() == store_id_authority() && receipt@.key() == id
        && receipt@.value() == registry,
        junco_core::verify::history_specs::no_invariant_failure(result),
        result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "store" }),
{
    proof { reveal(store_id_authority); }
    let ids = process_store_ids_ref();
    ids.with_state(Ghost(registry),
        |state: &mut StoreIdState, registry: Ghost<vstd::resource::Loc>|
            -> (result: Result<(u64, Tracked<StoreIdReceipt>), HistoryError>)
            requires store_id_state_acquired(*old(state), *ids),
            ensures store_id_issue_result(*old(state), *final(state), registry@, result),
        { issue_store_id(state, registry) })
}

/// A fresh process-wide owner id from the store-id allocator, for clients that tag handles with
/// their issuer (the analyzer's `RuleId`). Ids are issued in increasing order, so no two calls in
/// one process return the same id; the allocator's ghost receipt is not needed by these clients.
pub fn issue_owner_id() -> (result: Result<u64, HistoryError>)
    ensures result matches Ok(id) ==> id > 0,
        junco_core::verify::history_specs::no_invariant_failure(result),
        result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "store" }),
{
    let (id, _receipt) = allocate_store_id(Ghost(arbitrary()))?;
    Ok(id)
}

impl Store {
    /// `capacity` is the maximum number of distinct field names, shared by rules and records.
    pub fn new(capacity: usize) -> (result: Result<Self, HistoryError>)
        ensures result matches Ok(store) ==> store_wf(store) && store.capacity_spec() == capacity,
            result matches Ok(store) ==> store.config().mlimit is None && store.config().rlimit is None,
            if 1 <= capacity <= MAX_ARITY {
                result matches Err(e) ==> e == (HistoryError::IdExhausted { domain: "store" })
            } else {
                result matches Err(HistoryError::InvalidPolicy { path, message })
                    && path@ == "store"@ && message == "field capacity must be between 1 and MAX_ARITY"
            },
    {
        Self::with_limits(capacity, StoreLimits { mlimit: None, rlimit: None })
    }

    /// Constructs a store with immutable limits, shared by every history and rule using it.
    pub fn with_limits(capacity: usize, limits: StoreLimits) -> (result: Result<Self, HistoryError>)
        ensures result matches Ok(store) ==> store_wf(store) && store.capacity_spec() == capacity && store.config() == limits,
            if 1 <= capacity <= MAX_ARITY {
                result matches Err(e) ==> e == (HistoryError::IdExhausted { domain: "store" })
            } else {
                result matches Err(HistoryError::InvalidPolicy { path, message })
                    && path@ == "store"@ && message == "field capacity must be between 1 and MAX_ARITY"
            },
    {
        if capacity == 0 || capacity > MAX_ARITY {
            return Err(HistoryError::invalid_policy("store", "field capacity must be between 1 and MAX_ARITY"));
        }
        let tracked (mut authority, empty) = vstd::resource::map::GhostMapAuth::new(
            Map::<usize, vstd::resource::Loc>::empty());
        let ghost registry = authority.id();
        let tracked birth = authority.insert(0, registry);
        let (id, _receipt) = allocate_store_id(Ghost(registry))?;
        let state = State::new(capacity, Ghost(id), Tracked(authority));
        let mutex = NativeRegistry::new(state, Tracked(&birth));
        Ok(Self { id, registry: mutex, numeric_store: HistoryStore::new(capacity),
            limits: Arc::new(LimitState::new(limits)),
            #[cfg(verus_keep_ghost)]
            history_registry: Ghost(registry),
            #[cfg(verus_keep_ghost)]
            store_id_receipt: _receipt,
            #[cfg(verus_keep_ghost)]
            registry_birth: Tracked(birth),
        })
    }

    pub open(crate) spec fn config(&self) -> StoreLimits { self.limits.config }

    pub fn limits(&self) -> (r: StoreLimits) ensures r == self.config() { self.limits.config }

    pub fn graph_bytes(&self) -> usize { self.limits.graph.get() }

    pub fn history_bytes(&self) -> usize { self.limits.history.get() }

    pub fn limiter(&self) -> Metered { Metered { state: Arc::clone(&self.limits) } }

    pub closed spec fn capacity_spec(&self) -> nat { self.numeric_store.arity_spec() }

    pub fn capacity(&self) -> (n: usize)
        ensures n == self.capacity_spec(),
    { self.numeric_store.arity() }

    /// The process-wide byte interner for this capacity.
    pub fn numeric_store(&self) -> (result: &Arc<HistoryStore>)
        ensures *result == numeric_owner(*self),
            store_wf(*self) ==> *result == crate::store::verify::singleton_store(self.capacity_spec())
                && crate::store::verify::numeric_store_wf(**result)
                && result.arity_spec() == self.capacity_spec(),
    {
        &self.numeric_store
    }

    pub(crate) fn id(&self) -> (result: u64)
        ensures result == store_id(*self),
    {
        self.id
    }
    pub(crate) proof fn store_id_receipt_ref(tracked &self) -> (tracked result: &StoreIdReceipt)
        requires store_wf(*self),
        ensures result.id() == store_id_authority(), result.key() == self.id,
            result.value() == self.history_registry@,
    { self.store_id_receipt.borrow() }

    /// The checked allocation body publishes an immutable resource-backed receipt.
    pub(crate) fn allocate_history_id_for_resource(&self,
        Ghost(location): Ghost<vstd::resource::Loc>, Tracked(prior): Tracked<Option<&HistoryRegistration>>)
        -> (result: Result<(usize, Tracked<HistoryRegistration>, Tracked<crate::store::HistoryKeyReceipt>), HistoryError>)
        requires store_wf(*self),
            match prior { Some(registration) => registration.id() == registry_id(self), None => true },
        ensures result matches Ok((id, registration, receipt)) ==> 0 < id < usize::MAX
            && registration@.id() == registry_id(self) && registration@.key() == id
            && registration@.value() == location
            && receipt@.id() == crate::store::verify::history_authority() && receipt@.key() == id
            && receipt@.value() == (crate::store::HistoryIssuer::Record {
                store: registry_id(self), lifecycle: location })
            && match prior { Some(previous) => previous.key() < id, None => true },
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "history" }),
    {
        let ghost owner = self.id;
        let ghost registry = self.history_registry@;
        let ghost cap = self.capacity_spec();
        let ghost empty = empty_snapshot(cap);
        self.registry.with_state(Ghost(owner), Ghost(registry), Ghost(cap), Ghost(empty), Ghost(empty),
            &*self.numeric_store,
            |state: &mut State, numeric: &HistoryStore| -> (result: Result<(usize, Tracked<HistoryRegistration>, Tracked<crate::store::HistoryKeyReceipt>), HistoryError>)
                requires acquired(*old(state), owner, registry, cap, empty, empty),
                    crate::store::verify::numeric_store_wf(*numeric),
                    match prior { Some(previous) => previous.id() == registry, None => true },
                ensures publication_frame(*old(state), *final(state)),
                    junco_core::verify::history_specs::no_invariant_failure(result),
                    result matches Err(error) ==> error == (HistoryError::IdExhausted { domain: "history" }),
                    result matches Ok((id, registration, receipt)) ==> 0 < id < usize::MAX
                        && registration@.id() == registry && registration@.key() == id
                        && registration@.value() == location
                        && receipt@.id() == crate::store::verify::history_authority() && receipt@.key() == id
                        && receipt@.value() == (crate::store::HistoryIssuer::Record {
                            store: registry, lifecycle: location })
                        && match prior { Some(previous) => previous.key() < id, None => true },
            {
                state.allocate_history_id_for_resource(numeric, Ghost(location), Tracked(prior))
            })
    }

    /// Return the registered fields in numeric coordinate order, including untyped names.
    pub fn fields(&self) -> (out: Vec<(String, Option<Ty>)>)
        requires store_wf(*self),
        ensures exists|s: Snapshot| #[trigger] snapshot_published(registry_id(self), s)
            && snapshot_wf(s, self.capacity_spec()) && s.fields == fields::fields_view_of(out@),
    {
        let ghost owner = self.id;
        let ghost registry = self.history_registry@;
        let ghost cap = self.capacity_spec();
        let ghost empty = empty_snapshot(cap);
        let (rows, _witness) = self.registry.with_state(Ghost(owner), Ghost(registry), Ghost(cap), Ghost(empty), Ghost(empty), (),
            |state: &mut State, _: ()| -> (out: (Vec<(String, Option<Ty>)>, Ghost<Snapshot>))
                requires acquired(*old(state), owner, registry, cap, empty, empty),
                ensures *final(state) == *old(state), out.1@ == old(state).snapshot(),
                    fields::fields_view_of(out.0@) == out.1@.fields,
            { (state.fields.snapshot(), Ghost(state.snapshot())) });
        assert(snapshot_published(registry_id(self), _witness@));
        assert(snapshot_wf(_witness@, self.capacity_spec()));
        assert(fields::fields_view_of(rows@) == _witness@.fields);
        assert(exists|s: Snapshot| #[trigger] snapshot_published(registry_id(self), s)
            && snapshot_wf(s, self.capacity_spec()) && s.fields == fields::fields_view_of(rows@));
        rows
    }

    /// Encode a record against the same registry used for compiling rules.
    pub fn encode_record<L: Limits>(&self, record: &Record, limits: &mut L, world: &mut ObservationWorld)
        -> (out: Result<NumericEvent, HistoryError>)
        requires store_wf(*self),
        ensures exists|tx: Transaction| transaction_frame(self, empty_snapshot(self.capacity_spec()),
            empty_snapshot(self.capacity_spec()), tx) && #[trigger] encode_result(tx, *record, out),
    {
        let ghost empty = empty_snapshot(self.capacity_spec());
        self.encode_observed(record, limits, world, Ghost(empty), Ghost(empty)).0
    }

    /// Record the registry state bracketing this encoding, including partial growth on error.
    pub fn encode_observed<L: Limits>(&self, record: &Record, limits: &mut L, world: &mut ObservationWorld,
        Ghost(first): Ghost<Snapshot>, Ghost(second): Ghost<Snapshot>)
        -> (out: (Result<NumericEvent, HistoryError>, Ghost<Transaction>))
        requires store_wf(*self), snapshot_published(registry_id(self), first), snapshot_published(registry_id(self), second),
        ensures transaction_frame(self, first, second, out.1@), encode_result(out.1@, *record, out.0),
    {
        let ghost owner = self.id;
        let ghost registry = self.history_registry@;
        let ghost cap = self.capacity_spec();
        self.registry.with_state(Ghost(owner), Ghost(registry), Ghost(cap), Ghost(first), Ghost(second),
            (limits, world, &*self.numeric_store),
            |state: &mut State, ctx: (&mut L, &mut ObservationWorld, &HistoryStore)|
                -> (out: (Result<NumericEvent, HistoryError>, Ghost<Transaction>))
                requires acquired(*old(state), owner, registry, cap, first, second),
                    numeric_for(ctx.2, cap),
                ensures publication_frame(*old(state), *final(state)),
                    out.1@ == (Transaction { before: old(state).snapshot(), after: final(state).snapshot() }),
                    encode_result(out.1@, *record, out.0),
                    snapshot_extends(first, out.1@.after), snapshot_extends(second, out.1@.after),
            {
                let ghost before = state.snapshot();
                let (limits, world, numeric) = ctx;
                let mut encoder = BorrowedEncoder::new(&mut state.bytes, numeric);
                let result = fields::encode_record(&mut state.fields, &mut encoder, record, limits, world);
                encoder.finish();
                let ghost after = state.snapshot();
                proof {
                    lemma_snapshot_extends_transitive(first, before, after);
                    lemma_snapshot_extends_transitive(second, before, after);
                }
                (result, Ghost(Transaction { before, after }))
            })
    }

    /// Resolve names and lower constants atomically with respect to other registry users.
    pub fn lower_rule<L: Limits>(&self, rule: &Rule, limits: &mut L, world: &mut ObservationWorld)
        -> (out: Result<(RuleMode, FlatPair<u64>), CompileError>)
        requires store_wf(*self),
        ensures exists|tx: Transaction| transaction_frame(self, empty_snapshot(self.capacity_spec()),
            empty_snapshot(self.capacity_spec()), tx) && #[trigger] lower_result(tx, *rule, out),
    {
        let ghost empty = empty_snapshot(self.capacity_spec());
        self.lower_observed(rule, limits, world, Ghost(empty), Ghost(empty)).0
    }

    #[allow(clippy::type_complexity, reason = "the runtime result is paired with an erased transaction witness")]
    pub fn lower_observed<L: Limits>(&self, rule: &Rule, limits: &mut L, world: &mut ObservationWorld,
        Ghost(first): Ghost<Snapshot>, Ghost(second): Ghost<Snapshot>)
        -> (out: (Result<(RuleMode, FlatPair<u64>), CompileError>, Ghost<Transaction>))
        requires store_wf(*self), snapshot_published(registry_id(self), first), snapshot_published(registry_id(self), second),
        ensures transaction_frame(self, first, second, out.1@), lower_result(out.1@, *rule, out.0),
    {
        let ghost owner = self.id;
        let ghost registry = self.history_registry@;
        let ghost cap = self.capacity_spec();
        self.registry.with_state(Ghost(owner), Ghost(registry), Ghost(cap), Ghost(first), Ghost(second),
            (limits, world, &*self.numeric_store),
            |state: &mut State, ctx: (&mut L, &mut ObservationWorld, &HistoryStore)|
                -> (out: (Result<(RuleMode, FlatPair<u64>), CompileError>, Ghost<Transaction>))
                requires acquired(*old(state), owner, registry, cap, first, second), numeric_for(ctx.2, cap),
                ensures publication_frame(*old(state), *final(state)),
                    out.1@ == (Transaction { before: old(state).snapshot(), after: final(state).snapshot() }),
                    lower_result(out.1@, *rule, out.0),
                    snapshot_extends(first, out.1@.after), snapshot_extends(second, out.1@.after),
            {
                let ghost before = state.snapshot();
                let (limits, world, numeric) = ctx;
                let result = match junco_core::flatten::flatten_rule(rule, &mut state.fields, limits, world) {
                    Err(e) => Err(e),
                    Ok(flat) => {
                        let mut encoder = BorrowedEncoder::new(&mut state.bytes, numeric);
                        proof { assert(encoding::constants_in_domain(flat.source, language::value_domain())); }
                        let lowered = lower_flat(&flat.source, &mut encoder, limits, world);
                        encoder.finish();
                        match lowered {
                            Err(e) => Err(CompileError::Runtime(e)),
                            Ok(p) => {
                                proof { assert(named::flattened(*rule, flat, state.fields.fields())); }
                                Ok((flat.mode, p))
                            },
                        }
                    },
                };
                let ghost after = state.snapshot();
                proof {
                    lemma_snapshot_extends_transitive(first, before, after);
                    lemma_snapshot_extends_transitive(second, before, after);
                }
                (result, Ghost(Transaction { before, after }))
            })
    }
}

}

impl core::fmt::Debug for Store {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Store")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

/// Persistent observations of a record store. A snapshot belongs to a lock acquisition,
/// not an immutable `&Store`: other owners of the same Arc can register fields at any time.
pub mod verify {
    pub use super::HistoryRegistration;
    #[cfg(verus_keep_ghost)]
    pub use super::fields::numeric_values;
    #[cfg(verus_keep_ghost)]
    use super::*;
    #[cfg(verus_keep_ghost)]
    use history_syntax::spec::records::{RecordView, ty_le};
    #[cfg(not(verus_keep_ghost))]
    use vstd::prelude::verus;

    verus! {
    pub struct Snapshot {
        #[cfg(verus_keep_ghost)] pub fields: coord::RegistryView,
        #[cfg(verus_keep_ghost)] pub book: encoding::Codebook<history_syntax::Value>,
    }
    pub struct Transaction { pub before: Snapshot, pub after: Snapshot }
    }

    #[cfg(verus_keep_ghost)]
    verus! {

    /// Native allocation identity, independent of codebook and registry identities.
    pub closed spec fn same_store_owner(left: Arc<Store>, right: Arc<Store>) -> bool {
        arc_identity(left) == arc_identity(right)
    }

    pub proof fn lemma_same_store_owner_identity(left: Arc<Store>, right: Arc<Store>)
        ensures same_store_owner(left, right) == (arc_identity(left) == arc_identity(right)),
    {}

    pub(crate) proof fn empty_store_id_authority() -> (tracked result: StoreIdAuth)
        ensures result@ == Map::<u64, vstd::resource::Loc>::empty(),
    {
        let tracked (authority, empty) = StoreIdAuth::new(Map::empty());
        authority
    }

    pub open(crate) spec fn store_id_state_wf(state: StoreIdState) -> bool {
        forall|id: u64| #[trigger] (state.issued@)@.contains_key(id)
            <==> 0 < id <= state.last
    }

    pub open(crate) spec fn store_id_state_frame(before: StoreIdState, after: StoreIdState) -> bool {
        store_id_state_wf(after) && before.issued@.id() == after.issued@.id()
            && before.last <= after.last && (before.issued@)@ <= (after.issued@)@
    }

    pub(crate) uninterp spec fn store_ids_authority_id(ids: NativeStoreIds) -> vstd::resource::Loc;
    pub(crate) uninterp spec fn process_store_ids() -> NativeStoreIds;
    pub open(super) spec fn store_id_authority() -> vstd::resource::Loc {
        store_ids_authority_id(process_store_ids())
    }
    pub(crate) uninterp spec fn store_ids_mutex_valid(ids: NativeStoreIds) -> bool;

    pub open(crate) spec fn store_id_state_acquired(state: StoreIdState, ids: NativeStoreIds) -> bool {
        store_id_state_wf(state) && state.issued@.id() == store_ids_authority_id(ids)
    }

    pub open(crate) spec fn store_id_issue_result(before: StoreIdState, after: StoreIdState,
        registry: vstd::resource::Loc,
        result: Result<(u64, Tracked<StoreIdReceipt>), HistoryError>) -> bool {
        &&& store_id_state_frame(before, after)
        &&& match result {
            Ok((id, receipt)) => {
                &&& before.last < u64::MAX
                &&& id == before.last + 1
                &&& after.last == id
                &&& (after.issued@)@ == (before.issued@)@.insert(id, registry)
                &&& receipt@.id() == after.issued@.id()
                &&& receipt@.key() == id
                &&& receipt@.value() == registry
                &&& 0 < id <= after.last
            },
            Err(error) => {
                &&& before.last == u64::MAX
                &&& after.last == before.last
                &&& (after.issued@)@ == (before.issued@)@
                &&& error == HistoryError::IdExhausted { domain: "store" }
            },
        }
    }

    // Dropping the first consumer's receipt cannot recycle its authoritative entry.
    pub(crate) fn store_id_state_nonrecycling_client(Ghost(registry): Ghost<vstd::resource::Loc>)
        -> (result: StoreIdState)
        ensures store_id_state_wf(result), result.last == 2,
            (result.issued@)@ == map![1u64 => registry, 2u64 => registry],
    {
        let mut state = StoreIdState::new();
        {
            let first = issue_store_id(&mut state, Ghost(registry));
            assert(first matches Ok((id, _)) && id == 1);
        }
        let second = issue_store_id(&mut state, Ghost(registry));
        assert(second matches Ok((id, _)) && id == 2);
        state
    }

    pub(crate) fn store_id_state_max_client(state: &mut StoreIdState,
        Ghost(registry): Ghost<vstd::resource::Loc>)
        requires store_id_state_wf(*old(state)), old(state).last == u64::MAX - 1,
        ensures store_id_state_wf(*final(state)), final(state).last == u64::MAX,
            final(state).issued@.id() == old(state).issued@.id(),
            (final(state).issued@)@ == (old(state).issued@)@.insert(u64::MAX, registry),
    {
        let first = issue_store_id(state, Ghost(registry));
        assert(first matches Ok((id, _)) && id == u64::MAX);
        let ghost issued = (state.issued@)@;
        let second = issue_store_id(state, Ghost(registry));
        assert(second == Err(HistoryError::IdExhausted { domain: "store" }));
        assert((state.issued@)@ == issued);
    }

    pub(crate) proof fn lemma_registry_births_distinct(
        tracked left: &mut RegistryBirth, tracked right: &RegistryBirth)
        requires old(left).key() == 0, right.key() == 0,
        ensures *final(left) == *old(left), final(left).id() != right.id(),
    {
        if left.id() == right.id() {
            left.disjoint(right);
            assert(false);
        }
    }

    pub(crate) proof fn lemma_store_receipts_distinct(
        left_registry: vstd::resource::Loc, right_registry: vstd::resource::Loc,
        tracked left: &StoreIdReceipt, tracked right: &StoreIdReceipt)
        requires left.id() == right.id(), left.value() == left_registry,
            right.value() == right_registry, left_registry != right_registry,
        ensures left.key() != right.key(),
    {
        let tracked mut witness = left.duplicate();
        witness.intersection_agrees(right);
    }

    /// Two exclusively held stores own distinct registries and process-wide store IDs.
    pub proof fn lemma_distinct_stores(tracked left: &mut Store, tracked right: &Store)
        requires store_wf(*old(left)), store_wf(*right),
        ensures *final(left) == *old(left), registry_id(final(left)) != registry_id(right),
            store_id(*final(left)) != store_id(*right),
    {
        lemma_registry_births_distinct(left.registry_birth.borrow_mut(), right.registry_birth.borrow());
        lemma_store_receipts_distinct(left.history_registry@, right.history_registry@,
            left.store_id_receipt.borrow(), right.store_id_receipt.borrow());
    }

    pub open spec fn empty_snapshot(capacity: nat) -> Snapshot {
        Snapshot { fields: Seq::empty(), book: Seq::new(capacity, |_: int| Seq::empty()) }
    }

    pub open spec fn snapshot_wf(s: Snapshot, cap: nat) -> bool {
        coord::registry_wf(s.fields, cap) && s.book.len() == cap
            && encoding::maps_wf(s.book, language::value_equality(), language::value_domain())
    }

    pub open spec fn snapshot_extends(before: Snapshot, after: Snapshot) -> bool {
        coord::registry_extends(before.fields, after.fields) && before.book.len() == after.book.len()
            && encoding::extends(before.book, after.book, language::value_equality())
    }

    pub proof fn lemma_snapshot_extends_transitive(a: Snapshot, b: Snapshot, c: Snapshot)
        requires snapshot_extends(a, b), snapshot_extends(b, c),
        ensures snapshot_extends(a, c),
    {
        coord::lemma_registry_transitive(a.fields, b.fields, c.fields);
        encoding::lemma_extends_transitive(a.book, b.book, c.book, language::value_equality());
    }

    /// A finite snapshot retained from this registry; the native lock installs the initial
    /// snapshot and publishes only states that its checked callback actually acquired or restored.
    pub uninterp spec fn snapshot_published(registry: vstd::resource::Loc, state: Snapshot) -> bool;

    pub open spec fn transaction_frame(store: &Store, first: Snapshot, second: Snapshot, tx: Transaction) -> bool {
        &&& snapshot_published(registry_id(store), tx.before)
        &&& snapshot_published(registry_id(store), tx.after)
        &&& snapshot_wf(tx.before, store.capacity_spec()) && snapshot_wf(tx.after, store.capacity_spec())
        &&& snapshot_extends(first, tx.before) && snapshot_extends(second, tx.before)
        &&& snapshot_extends(tx.before, tx.after)
        &&& snapshot_extends(first, tx.after) && snapshot_extends(second, tx.after)
    }

    pub open spec fn record_encoded(s: Snapshot, r: RecordView, n: NumericEvent) -> bool {
        language::record_encoded(s.fields, s.book, r, numeric_values(n))
    }

    pub open spec fn encode_result(tx: Transaction, r: Record, result: Result<NumericEvent, HistoryError>) -> bool {
        fields::encode_result(tx.before.fields, tx.after.fields, tx.after.book, tx.before.book.len(), r, result)
    }

    pub open spec fn lower_result(tx: Transaction, r: Rule, result: Result<(RuleMode, FlatPair<u64>), CompileError>) -> bool {
        &&& named::registry_from(tx.before.fields, tx.after.fields, r@)
        &&& match result {
            Ok((mode, p)) => mode == r.mode && p.head@.len() == tx.before.book.len()
                && junco_core::flat::verify::structural_wf(p) && dsl::rule_wf(r@)
                && ty_le(dsl::rule_ty(r@), coord::registry_ty(tx.after.fields))
                && language::compiled(r, p, tx.after.fields, tx.after.book),
            Err(e) => named::compile_error(e, r@, tx.before.fields, tx.before.book.len()),
        }
    }

    pub open(crate) spec fn registry_id(store: &Store) -> vstd::resource::Loc { store.history_registry@ }
    pub open(crate) spec fn store_id(store: Store) -> u64 { store.id }
    pub open(super) spec fn numeric_owner(store: Store) -> Arc<HistoryStore> { store.numeric_store }

    pub(crate) open(crate) spec fn numeric_for(numeric: &HistoryStore, cap: nat) -> bool {
        crate::store::verify::numeric_store_wf(*numeric) && numeric.arity_spec() == cap
    }

    pub open(crate) spec fn store_wf(store: Store) -> bool {
        let cap = store.capacity_spec();
        &&& 1 <= cap <= MAX_ARITY && store.id > 0
        &&& mutex_valid(store.registry, store.id, store.history_registry@, cap)
        &&& snapshot_published(store.history_registry@, empty_snapshot(cap))
        &&& store.numeric_store == crate::store::verify::singleton_store(cap) && numeric_for(&*store.numeric_store, cap)
        &&& store.store_id_receipt@.id() == store_id_authority() && store.store_id_receipt@.key() == store.id
        &&& store.store_id_receipt@.value() == store.history_registry@
        &&& store.registry_birth@.id() == store.history_registry@ && store.registry_birth@.key() == 0
        &&& store.registry_birth@.value() == store.history_registry@
    }

    pub proof fn lemma_empty_snapshot(store: &Store)
        requires store_wf(*store),
        ensures snapshot_published(registry_id(store), empty_snapshot(store.capacity_spec())),
            snapshot_wf(empty_snapshot(store.capacity_spec()), store.capacity_spec()),
    {}

    pub proof fn registrations_agree(tracked left: &HistoryRegistration, tracked right: &HistoryRegistration)
        requires left.id() == right.id(), left.key() == right.key(),
        ensures left.value() == right.value(),
    {
        let tracked mut left_map = left.duplicate().submap();
        left_map.combine_points_to(right.duplicate());
    }


    pub(super) open(super) spec fn same_payload(before: State, after: State) -> bool {
        before.fields == after.fields && before.bytes == after.bytes && before.owner == after.owner
    }

    // Local keys may be sparse: every registry uses the same process-wide allocator.
    pub(super) open(super) spec fn registrations_wf(books: State) -> bool {
        books.next_history > 0 && (books.history_resources@)@.contains_key(0)
            && (books.history_resources@)@[0] == books.history_resources@.id()
            && (forall|id: usize| (books.history_resources@)@.contains_key(id) ==> id < books.next_history)
            && match books.latest_history@ {
                None => books.next_history == 1,
                Some(receipt) => receipt.id() == crate::store::verify::history_authority()
                    && receipt.key() + 1 == books.next_history,
            }
    }
    pub(super) open(super) spec fn state_wf(s: State) -> bool {
        registrations_wf(s) && coord::registry_wf(s.fields.fields(), s.fields.capacity_spec())
            && s.bytes.wf(s.fields.capacity_spec()) && snapshot_wf(s.snapshot(), s.fields.capacity_spec())
    }

    pub(crate) uninterp spec fn mutex_valid(mutex: NativeRegistry, owner: u64, registry: vstd::resource::Loc, cap: nat) -> bool;

    pub(super) open(super) spec fn acquired(s: State, owner: u64, registry: vstd::resource::Loc, cap: nat,
        first: Snapshot, second: Snapshot) -> bool {
        state_wf(s) && s.owner@ == owner && s.history_resources@.id() == registry && s.fields.capacity_spec() == cap
            && snapshot_published(registry, s.snapshot()) && snapshot_extends(first, s.snapshot())
            && snapshot_extends(second, s.snapshot())
    }

    pub(super) open(super) spec fn publication_frame(a: State, b: State) -> bool {
        state_wf(b) && a.owner@ == b.owner@ && a.fields.capacity_spec() == b.fields.capacity_spec()
            && a.history_resources@.id() == b.history_resources@.id()
            && (a.history_resources@)@.submap_of((b.history_resources@)@) && a.next_history <= b.next_history
            && snapshot_extends(a.snapshot(), b.snapshot())
    }

    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_allocator_rejects_wrap_without_global_mutation() {
        assert_eq!(checked_successor(0, "store").unwrap(), 1);
        assert_eq!(checked_successor(u64::MAX - 1, "store").unwrap(), u64::MAX);
        assert!(matches!(
            checked_successor(u64::MAX, "store"),
            Err(HistoryError::IdExhausted { domain: "store" })
        ));
    }

    #[test]
    fn store_and_history_ids_are_process_wide() {
        let a = Arc::new(Store::new(1).unwrap());
        let owner = issue_owner_id().unwrap();
        let b = Arc::new(Store::new(1).unwrap());
        assert!(a.id() < owner && owner < b.id());
        let h = crate::history::History::new(Arc::clone(&a)).unwrap();
        let other = crate::history::History::new(b).unwrap();
        let fork = h.try_clone().unwrap();
        assert!(h.id() < other.id() && other.id() < fork.id());
    }

    #[test]
    fn failed_rule_retains_its_first_type_registration() {
        use history_syntax::{AtomPattern, Comparison, Head, Pattern, RegexExpr, TestExpr};
        use junco_core::limits::Unmetered;
        let store = Store::new(1).unwrap();
        let rule = Rule::new(
            RuleMode::Require,
            Head::new([("size", Pattern::constant(3_i64))]),
            RegexExpr::Test(TestExpr::Atom {
                comparison: Comparison::Eq,
                pattern: AtomPattern::new("size", Pattern::constant("big")),
            }),
        );
        assert!(
            matches!(store.lower_rule(&rule, &mut Unmetered, &mut ObservationWorld),
            Err(CompileError::FieldType { field, expected: Ty::Int, found: Ty::Str }) if field == "size")
        );
        assert_eq!(store.fields(), [(String::from("size"), Some(Ty::Int))]);
    }

    #[test]
    fn unsupported_capacities_do_not_create_stores() {
        for capacity in [0, MAX_ARITY + 1, usize::MAX] {
            assert!(
                matches!(Store::new(capacity), Err(HistoryError::InvalidPolicy { path, message })
                if path == "store" && message == "field capacity must be between 1 and MAX_ARITY")
            );
        }
        for capacity in 1..=MAX_ARITY {
            assert_eq!(Store::new(capacity).unwrap().capacity(), capacity);
        }
    }

    #[test]
    fn exhausted_history_registration_keeps_existing_owner() {
        let store = Arc::new(Store::new(1).unwrap());
        let q = Record::new([("size", history_syntax::Value::int(3))]);
        let h = crate::history::History::from_events(Arc::clone(&store), [q.clone()]).unwrap();
        let id = h.id();
        store.registry.inner.lock().next_history = usize::MAX;
        assert!(matches!(
            h.try_clone(),
            Err(HistoryError::IdExhausted { domain: "history" })
        ));
        assert!(matches!(
            crate::history::History::new(Arc::clone(&store)),
            Err(HistoryError::IdExhausted { domain: "history" })
        ));
        assert_eq!(h.id(), id);
        assert_eq!(h.as_slice(), &[q]);
        assert_eq!(h.numeric().revision(), 0);
        assert_eq!(store.fields(), [(String::from("size"), Some(Ty::Int))]);
    }
}

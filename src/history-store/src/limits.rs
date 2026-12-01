// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Store-local limits shared by its typed or native handles.
use crate::graph::GRAPH_ARENA_BYTES;
use alloc::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use junco_core::limits::{LimitError, Limits};
use vstd::prelude::*;

verus! {

/// Immutable resource ceilings for a store. `None` means unlimited.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StoreLimits {
    /// Accounted bytes, split between the graph (floor of half) and retained rows (the rest).
    pub mlimit: Option<usize>,
    /// Caps each rule's source regex entries and graph-normalizing calls separately at admission,
    /// then atomic test evaluations per rule and history event during replay.
    pub rlimit: Option<u64>,
}

#[verifier::external_body]
struct ByteCount(AtomicUsize);

impl ByteCount {
    #[verifier::external_body]
    fn new() -> Self { Self(AtomicUsize::new(0)) }

    #[verifier::external_body]
    fn get(&self) -> usize { self.0.load(Relaxed) }

    #[verifier::external_body]
    fn add(&self, bytes: usize) {
        if bytes != 0 { self.0.fetch_add(bytes, Relaxed); }
    }

    #[verifier::external_body]
    fn sub(&self, bytes: usize) {
        if bytes != 0 { self.0.fetch_sub(bytes, Relaxed); }
    }

    // On refusal fetch_update returns the observation without publishing any charge.
    #[verifier::external_body]
    fn try_charge(&self, bytes: usize, limit: usize) -> Result<(), usize> {
        self.0.fetch_update(Relaxed, Relaxed, |used| admitted_total(used, bytes, limit))
            .map(|_| ())
    }
}

fn admitted_total(used: usize, bytes: usize, limit: usize) -> (r: Option<usize>)
    ensures match r {
        Some(n) => n == used + bytes && n <= limit,
        None => used + bytes > limit,
    },
{
    match used.checked_add(bytes) {
        Some(total) if total <= limit => Some(total),
        _ => None,
    }
}

struct LimitState {
    config: StoreLimits,
    graph: ByteCount,
    history: ByteCount,
}

/// A shared handle to a single store's configuration and accounting.
#[doc(hidden)]
pub struct Metered(Arc<LimitState>);

impl Clone for Metered {
    fn clone(&self) -> (r: Self) ensures r == *self {
        Self(Arc::clone(&self.0))
    }
}

impl Metered {
    pub fn new(config: StoreLimits) -> (r: Self) ensures r.config() == config {
        Self(Arc::new(LimitState { config, graph: ByteCount::new(), history: ByteCount::new() }))
    }

    pub closed spec fn config(&self) -> StoreLimits { self.0.config }

    pub fn limits(&self) -> (r: StoreLimits) ensures r == self.config() { self.0.config }
    pub fn graph_bytes(&self) -> usize { self.0.graph.get() }
    pub fn history_bytes(&self) -> usize { self.0.history.get() }

    pub fn history_budget(&self) -> (r: Option<usize>)
        ensures r.is_none() == self.config().mlimit.is_none(),
            self.config().mlimit matches Some(n) ==> r == Some((n - n / 2) as usize),
    {
        let n = self.0.config.mlimit?;
        Some(n - n / 2)
    }

    pub(crate) fn add_history(&self, bytes: usize) { self.0.history.add(bytes) }
    pub(crate) fn sub_history(&self, bytes: usize) { self.0.history.sub(bytes) }

    pub fn charge_graph(&self, bytes: usize) -> (r: Result<(), LimitError>)
        ensures r matches Err(e) ==> e is MemoryLimitExceeded,
    {
        let limit = match self.0.config.mlimit { Some(n) => n / 2, None => usize::MAX };
        match self.0.graph.try_charge(bytes, limit) {
            Ok(()) => Ok(()),
            Err(used) => Err(LimitError::MemoryLimitExceeded {
                usage: used.saturating_add(bytes) as u64, limit: limit as u64,
            }),
        }
    }

    pub(crate) fn reserve_key<K>(&self) -> (r: Result<PendingKey<'_>, LimitError>)
        ensures r matches Err(e) ==> e is MemoryLimitExceeded,
    {
        let bytes = core::mem::size_of::<K>().saturating_add(24);
        self.charge_graph(bytes)?;
        Ok(PendingKey(&self.0.graph, bytes))
    }

    pub fn reserve_graph_arena(&self) -> Result<GraphReservation, LimitError> {
        self.charge_graph(GRAPH_ARENA_BYTES)?;
        Ok(GraphReservation(Arc::clone(&self.0)))
    }
}

/// Reservation for all six chunks of one live rule generation.
#[doc(hidden)]
#[must_use]
pub struct GraphReservation(Arc<LimitState>);

// Until the key is inserted, both a fallible reservation and a user-defined Hash panic refund it.
#[must_use]
pub(crate) struct PendingKey<'a>(&'a ByteCount, usize);

impl PendingKey<'_> {
    pub(crate) fn retain(&mut self) { self.1 = 0; }
}

impl Limits for Metered {
    fn rlimit(&self) -> (r: Option<u64>) ensures r == self.config().rlimit { self.0.config.rlimit }
    fn checkpoint(&mut self) -> Result<(), LimitError> { Ok(()) }
    fn publication_checkpoint(&mut self) -> Result<(), LimitError> { Ok(()) }
    // The hard graph cap is enforced at reservation; the history share is soft.
    fn enforce_memory(&mut self) -> Result<(), LimitError> { Ok(()) }
    fn charge(&mut self, bytes: usize) -> Result<(), LimitError> { self.charge_graph(bytes) }
}
}

impl core::fmt::Debug for Metered {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Metered")
            .field("limits", &self.limits())
            .field("graph_bytes", &self.graph_bytes())
            .field("history_bytes", &self.history_bytes())
            .finish()
    }
}

#[verus_verify(external)]
impl Drop for GraphReservation {
    fn drop(&mut self) {
        self.0.graph.sub(GRAPH_ARENA_BYTES);
    }
}

#[verus_verify(external)]
impl Drop for PendingKey<'_> {
    fn drop(&mut self) {
        self.0.sub(self.1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overflow_cannot_wrap_even_an_unlimited_graph_counter() {
        let meter = Metered::new(StoreLimits::default());
        meter.charge_graph(usize::MAX).unwrap();
        assert_eq!(
            meter.charge_graph(1),
            Err(LimitError::MemoryLimitExceeded {
                usage: usize::MAX as u64,
                limit: usize::MAX as u64,
            })
        );
        assert_eq!(meter.graph_bytes(), usize::MAX);
    }
}

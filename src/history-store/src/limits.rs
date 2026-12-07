//! Regex node limits and memory accounting shared by a store's owners.
use crate::graph::GRAPH_ARENA_BYTES;
use crate::record::{Store, StoreLimits};
use alloc::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use junco_core::limits::{LimitError, Limits};
use vstd::prelude::*;

verus! {
#[verifier::external_body]
pub(crate) struct ByteCount(AtomicUsize);

impl ByteCount {
    #[verifier::external_body]
    fn new() -> Self { Self(AtomicUsize::new(0)) }

    #[verifier::external_body]
    pub(crate) fn get(&self) -> usize { self.0.load(Relaxed) }

    #[verifier::external_body]
    pub(crate) fn add(&self, bytes: usize) {
        if bytes != 0 {
            self.0.fetch_add(bytes, Relaxed);
        }
    }

    #[verifier::external_body]
    pub(crate) fn sub(&self, bytes: usize) {
        if bytes != 0 {
            self.0.fetch_sub(bytes, Relaxed);
        }
    }
}

pub(crate) struct LimitState {
    pub(crate) config: StoreLimits,
    pub(crate) graph: ByteCount,
    pub(crate) history: ByteCount,
}

impl LimitState {
    pub(crate) fn new(config: StoreLimits) -> (state: Self)
        ensures state.config == config,
    { Self { config, graph: ByteCount::new(), history: ByteCount::new() } }

    pub(crate) fn graph_budget(&self) -> Option<usize> {
        let n = self.config.mlimit?;
        Some(n / 2)
    }

    #[verifier::external_body]
    fn charge_graph(&self, bytes: usize) -> Result<(), LimitError> {
        let limit = self.graph_budget().unwrap_or(usize::MAX);
        // Never publish an over-budget total, even transiently to another thread.
        self.graph.0.fetch_update(Relaxed, Relaxed, |used| {
            used.checked_add(bytes).filter(|total| *total <= limit)
        }).map(|_| ()).map_err(|used| LimitError::MemoryLimitExceeded {
            usage: used.saturating_add(bytes) as u64,
            limit: limit as u64,
        })
    }

    pub(crate) fn history_budget(&self) -> (r: Option<usize>)
        ensures r.is_none() == self.config.mlimit.is_none(),
    {
        let n = self.config.mlimit?;
        Some(n - n / 2)
    }
}

/// One rule's six arena chunks, charged to the store that owns the rule.
#[doc(hidden)]
#[must_use]
pub struct GraphReservation(Arc<LimitState>);

impl Store {
    #[doc(hidden)]
    pub fn reserve_graph_arena(&self) -> Result<GraphReservation, LimitError> {
        self.limits.charge_graph(GRAPH_ARENA_BYTES)?;
        Ok(GraphReservation(Arc::clone(&self.limits)))
    }
}

/// Store-backed limit configuration and shared memory accounting. Node budgets are local to the matcher and compiler.
pub struct Metered {
    pub(crate) state: Arc<LimitState>,
}
}

#[verus_verify(external)]
impl Drop for GraphReservation {
    fn drop(&mut self) {
        self.0.graph.0.fetch_sub(GRAPH_ARENA_BYTES, Relaxed);
    }
}

#[verus_verify]
impl Limits for Metered {
    fn rlimit(&self) -> Option<u64> {
        self.state.config.rlimit
    }

    fn checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }

    fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }

    #[verus_verify(external_body)]
    fn enforce_memory(&mut self) -> Result<(), LimitError> {
        if let Some(limit) = self.state.graph_budget() {
            let usage = self.state.graph.get();
            if usage > limit {
                return Err(LimitError::MemoryLimitExceeded {
                    usage: usage as u64,
                    limit: limit as u64,
                });
            }
        }
        Ok(())
    }

    fn charge(&mut self, bytes: usize) -> Result<(), LimitError> {
        self.state.charge_graph(bytes)
    }
}

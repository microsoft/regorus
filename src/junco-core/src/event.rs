//! Request and grant records at the authorization boundary.

use history_syntax::Record;
use vstd::prelude::*;

/// Capability request with opaque caller metadata.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request<M> {
    /// Record evaluated by the policy.
    pub event: Record,
    /// Opaque value passed through unchanged on grant.
    pub metadata: M,
}

#[verus_verify]
impl<M> Request<M> {
    /// Creates a request from an event and opaque metadata.
    #[verus_spec(result => ensures result.event == event, result.metadata == metadata)]
    pub fn new(event: Record, metadata: M) -> Self {
        Self { event, metadata }
    }
}

/// Accepted request echoed at the authorization boundary.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grant<M> {
    /// Accepted record, also appended to committed history.
    pub event: Record,
    /// Original request metadata, preserved unchanged.
    pub metadata: M,
}

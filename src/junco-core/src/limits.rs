// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

#![allow(dead_code)]

use core::fmt;
use core::time::Duration;
use vstd::prelude::{verus_spec, verus_verify};

/// Errors reported when execution resource ceilings are enforced.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LimitError {
    /// Reported when the execution timer observes elapsed time beyond the configured limit.
    TimeLimitExceeded {
        /// Elapsed work duration when the threshold was exceeded.
        elapsed: Duration,
        /// Configured time limit.
        limit: Duration,
    },
    /// One rule exceeded its regex constructor budget or its node budget for a single event.
    ResourceLimitExceeded {
        /// Units consumed before the failure (equal to the configured cap).
        used: u64,
        /// Configured number of node visits.
        limit: u64,
    },
    /// Reported when the memory tracker estimates usage beyond the configured limit.
    MemoryLimitExceeded {
        /// Estimated bytes in use when the limit was detected.
        usage: u64,
        /// Configured memory ceiling in bytes.
        limit: u64,
    },
    /// Reported when a compiled regex NFA exceeds the configured size limit.
    RegexSizeLimitExceeded {
        /// Configured compiled-NFA size ceiling in bytes.
        limit: usize,
    },
    /// Reported when generic Serde serialization exhausts its container callback budget.
    SerializationDepthExceeded {
        /// Maximum simultaneously active container serializers.
        limit: usize,
    },
}

impl fmt::Debug for LimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TimeLimitExceeded { elapsed, limit } => f
                .debug_struct("TimeLimitExceeded")
                .field("elapsed", elapsed)
                .field("limit", limit)
                .finish(),
            Self::ResourceLimitExceeded { used, limit } => f
                .debug_struct("ResourceLimitExceeded")
                .field("used", used)
                .field("limit", limit)
                .finish(),
            Self::MemoryLimitExceeded { usage, limit } => f
                .debug_struct("MemoryLimitExceeded")
                .field("usage", usage)
                .field("limit", limit)
                .finish(),
            Self::RegexSizeLimitExceeded { limit } => f
                .debug_struct("RegexSizeLimitExceeded")
                .field("limit", limit)
                .finish(),
            Self::SerializationDepthExceeded { limit } => f
                .debug_struct("SerializationDepthExceeded")
                .field("limit", limit)
                .finish(),
        }
    }
}

impl fmt::Display for LimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TimeLimitExceeded { elapsed, limit } => {
                let elapsed_ns = elapsed.as_nanos();
                let limit_ns = limit.as_nanos();
                write!(
                    f,
                    "execution exceeded time limit (elapsed={}ns, limit={}ns)",
                    elapsed_ns, limit_ns
                )
            }
            Self::ResourceLimitExceeded { used, limit } => write!(
                f,
                "execution exceeded resource limit (used={used} units, limit={limit} units)"
            ),
            Self::MemoryLimitExceeded { usage, limit } => {
                write!(
                    f,
                    "execution exceeded memory limit (usage={} bytes, limit={} bytes)",
                    usage, limit
                )
            }
            Self::RegexSizeLimitExceeded { limit } => {
                write!(f, "compiled regex exceeded size limit ({} bytes)", limit)
            }
            Self::SerializationDepthExceeded { limit } => {
                write!(f, "value serialization exceeds {limit} nested containers")
            }
        }
    }
}

impl core::error::Error for LimitError {}

/// Maximum retained symbolic graph payload in bytes.
#[verus_verify]
pub const MAX_GRAPH_BYTES: usize = 100 * 1024;

/// Host resource observations used by the shared history engine.
#[verus_verify]
pub trait Limits {
    /// Node budget for compiling one rule or matching one rule against one event.
    fn rlimit(&self) -> Option<u64> {
        None
    }

    fn checkpoint(&mut self) -> Result<(), LimitError>;
    fn publication_checkpoint(&mut self) -> Result<(), LimitError>;
    fn enforce_memory(&mut self) -> Result<(), LimitError>;
    /// Admit retained graph bytes before publishing them.
    fn charge(&mut self, _bytes: usize) -> Result<(), LimitError> {
        Ok(())
    }
}

/// Stack-local budget for compiling one rule or evaluating one concrete event.
#[verus_verify]
pub struct NodeBudget {
    limit: Option<u64>,
    remaining: u64,
}

#[verus_verify]
impl NodeBudget {
    pub fn new(limit: Option<u64>) -> Self {
        Self {
            limit,
            remaining: limit.unwrap_or(0),
        }
    }

    pub fn spend(&mut self, units: u64) -> Result<(), LimitError> {
        if let Some(limit) = self.limit {
            if units > self.remaining {
                self.remaining = 0;
                return Err(LimitError::ResourceLimitExceeded { used: limit, limit });
            }
            self.remaining -= units;
        }
        Ok(())
    }
}

/// No configured host budget; allocation and structural bounds still apply.
#[verus_verify]
pub struct Unmetered;

#[verus_verify]
impl Limits for Unmetered {
    #[verus_spec(result => ensures result == Ok(()))]
    fn checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }

    #[verus_spec(result => ensures result == Ok(()))]
    fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }

    #[verus_spec(result => ensures result == Ok(()))]
    fn enforce_memory(&mut self) -> Result<(), LimitError> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maximum_budget_reports_exhaustion_without_overflow() {
        let mut budget = NodeBudget::new(Some(u64::MAX));
        assert_eq!(budget.spend(u64::MAX), Ok(()));
        assert_eq!(budget.spend(0), Ok(()));
        assert_eq!(
            budget.spend(1),
            Err(LimitError::ResourceLimitExceeded {
                used: u64::MAX,
                limit: u64::MAX
            })
        );
    }
}

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Rego history rules (`history.require`/`history.forbid`) over named records, lowered by
//! the RVM compiler onto one Junco record store; this module owns the store facade, limits
//! adapter and portable-source flattening.

pub(crate) mod limits;
pub(crate) mod store;

pub use history_store::StoreLimits;
pub use history_syntax::{Record, Ty, Value};
pub use junco_core::HistoryError;
pub use store::{HistoryHandle, HistoryStore};

use crate::rvm::program::HistoryTableRule;
use crate::utils::limits::ExecutionTimer;
use alloc::vec::Vec;
use history_store::record::fields::FieldRegistry;
use history_syntax::{Rule, MAX_ARITY};
use junco_core::observation::ObservationWorld;
use junco_core::CompileError;

/// Flatten one named rule against a rule-local field registry; constants stay portable values.
pub(crate) fn table_rule(rule: &Rule) -> Result<HistoryTableRule, CompileError> {
    let mut registry = FieldRegistry::new(MAX_ARITY);
    let mut timer = ExecutionTimer::new(None);
    let mut limits = limits::RegorusLimits {
        timer: &mut timer,
        meter: None,
    };
    let flat = junco_core::flatten_rule(rule, &mut registry, &mut limits, &mut ObservationWorld)?;
    let fields: Vec<_> = registry
        .entries()
        .iter()
        .map(|entry| entry.0.clone())
        .collect();
    Ok(HistoryTableRule {
        mode: flat.mode,
        fields,
        source: flat.source,
    })
}

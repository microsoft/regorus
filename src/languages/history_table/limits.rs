// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use crate::utils::limits::{
    check_memory_limit_if_needed, enforce_memory_limit, monotonic_now, ExecutionTimer, LimitError,
};
use history_store::Metered;
use junco_core::limits::Limits;
use vstd::prelude::*;

/// The VM deadline and process memory limit, plus the owning store's budgets when attached.
#[verus_verify]
pub struct RegorusLimits<'a> {
    pub(crate) timer: &'a mut ExecutionTimer,
    pub(crate) meter: Option<Metered>,
}

#[verus_verify]
impl RegorusLimits<'_> {
    #[cold]
    #[inline(never)]
    fn deadline_check(&mut self) -> Result<(), LimitError> {
        if let Some(now) = monotonic_now() {
            self.timer.check_now(now)?;
        }
        Ok(())
    }
}

#[verus_verify]
impl Limits for RegorusLimits<'_> {
    fn rlimit(&self) -> Option<u64> {
        self.meter.as_ref()?.rlimit()
    }

    fn charge(&mut self, bytes: usize) -> Result<(), LimitError> {
        if let Some(meter) = self.meter.as_mut() {
            meter.charge(bytes)?;
        }
        Ok(())
    }

    fn spend_constructor(&mut self) -> Result<(), LimitError> {
        if let Some(meter) = self.meter.as_mut() {
            meter.spend_constructor()?;
        }
        Ok(())
    }

    #[inline(always)]
    fn checkpoint(&mut self) -> Result<(), LimitError> {
        if self.timer.accumulate(1) {
            self.deadline_check()?;
        }
        check_memory_limit_if_needed()?;
        Ok(())
    }

    fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
        if self.timer.config().is_some() {
            if let Some(now) = monotonic_now() {
                self.timer.check_now(now)?;
            }
        }
        self.checkpoint()
    }

    fn enforce_memory(&mut self) -> Result<(), LimitError> {
        enforce_memory_limit()?;
        if let Some(meter) = self.meter.as_mut() {
            meter.enforce_memory()?;
        }
        Ok(())
    }
}

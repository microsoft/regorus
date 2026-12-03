// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use super::execution_model::SuspendReason;
use crate::utils::diagnostic::bounded;
use crate::value::DiagnosticValue;
use alloc::string::String;
use alloc::vec::Vec;
use core::time::Duration;
use thiserror::Error;

/// VM execution errors.
///
/// Display and Debug summarize payloads; [`DiagnosticValue`] fields retain their original data.
#[derive(Error, Clone, PartialEq)]
pub enum VmError {
    #[error("Rule call depth exceeded limit {limit} (pc={pc})")]
    RuleCallDepthExceeded { limit: usize, pc: usize },

    #[error("Execution stopped: exceeded maximum instruction limit of {limit} after {executed} instructions (pc={pc})")]
    InstructionLimitExceeded {
        limit: usize,
        executed: usize,
        pc: usize,
    },

    #[error("Execution exceeded time limit (elapsed={elapsed:?}, limit={limit:?}, pc={pc})")]
    TimeLimitExceeded {
        elapsed: Duration,
        limit: Duration,
        pc: usize,
    },

    #[error("Execution exceeded memory limit (usage={usage} bytes, limit={limit} bytes, pc={pc})")]
    MemoryLimitExceeded { usage: u64, limit: u64, pc: usize },

    /// A history rule exceeded a construction budget or one event's atomic-test budget.
    #[error("History rule exceeded rlimit (used={used}, limit={limit}, pc={pc})")]
    ResourceLimitExceeded { used: u64, limit: u64, pc: usize },

    #[error(
        "Execution exceeded memory budget (usage={usage} bytes, budget={budget} bytes, pc={pc})"
    )]
    MemoryBudgetExceeded { usage: u64, budget: u64, pc: usize },

    #[error("Memory budgets are not supported for suspendable execution (pc={pc})")]
    MemoryBudgetUnsupportedInSuspendableExecution { pc: usize },

    #[error("Compiled regex exceeded size limit ({limit} bytes, pc={pc})")]
    RegexSizeLimitExceeded { limit: usize, pc: usize },

    #[error("history_step requires the `history` feature (pc={pc})")]
    HistoryFeatureDisabled { pc: usize },

    /// Typed native history failures are never ordinary rule failures.
    #[cfg(feature = "history")]
    #[error("{source} (pc={pc})")]
    History {
        source: crate::languages::history_table::HistoryError,
        pc: usize,
    },

    #[cfg(feature = "history")]
    #[error("History attachment and typed input are required (pc={pc})")]
    HistoryContextMissing { pc: usize },

    #[cfg(feature = "history")]
    #[error("History execution is active (pc={pc})")]
    HistoryExecutionActive { pc: usize },

    #[cfg(feature = "history")]
    #[error("history_step params index {index} out of bounds (pc={pc})")]
    InvalidHistoryStepParams { index: u16, pc: usize },

    #[cfg(feature = "history")]
    #[error("History table index {index} out of bounds (pc={pc})")]
    InvalidHistoryTableIndex { index: u16, pc: usize },

    #[cfg(feature = "history")]
    #[error("History table {table} rule index {rule} out of bounds (pc={pc})")]
    InvalidHistoryRuleIndex { table: u16, rule: u16, pc: usize },

    #[cfg(feature = "history")]
    #[error("history_step batch_size {batch_size} must be greater than zero (pc={pc})")]
    InvalidHistoryBatchSize { batch_size: u32, pc: usize },

    #[error("Value serialization exceeds {limit} nested containers (pc={pc})")]
    SerializationDepthExceeded { limit: usize, pc: usize },

    #[error("Literal index {index} out of bounds (pc={pc})")]
    LiteralIndexOutOfBounds { index: u16, pc: usize },

    #[error("Register {register} does not contain an object (value={value:?}, pc={pc})")]
    RegisterNotObject {
        register: u8,
        value: DiagnosticValue,
        pc: usize,
    },

    #[error("ObjectCreate: template is not an object (pc={pc}, template={template:?})")]
    ObjectCreateInvalidTemplate {
        template: DiagnosticValue,
        pc: usize,
    },

    #[error("Register {register} does not contain an array (value={value:?}, pc={pc})")]
    RegisterNotArray {
        register: u8,
        value: DiagnosticValue,
        pc: usize,
    },

    #[error("Register {register} does not contain a set (value={value:?}, pc={pc})")]
    RegisterNotSet {
        register: u8,
        value: DiagnosticValue,
        pc: usize,
    },

    #[error("Register index {index} out of bounds (pc={pc}, register_count={register_count})")]
    RegisterIndexOutOfBounds {
        index: u8,
        pc: usize,
        register_count: usize,
    },

    #[error("Rule index {index} out of bounds (pc={pc}, available={available})")]
    RuleIndexOutOfBounds {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Rule index {index} has no info (pc={pc}, available={available})")]
    RuleInfoMissing {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid object create params index: {index} (pc={pc}, available={available})")]
    InvalidObjectCreateParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid template literal index: {index} (pc={pc}, available={available})")]
    InvalidTemplateLiteralIndex {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid chained index params index: {index} (pc={pc}, available={available})")]
    InvalidChainedIndexParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid array create params index: {index} (pc={pc}, available={available})")]
    InvalidArrayCreateParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid set create params index: {index} (pc={pc}, available={available})")]
    InvalidSetCreateParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid virtual data document lookup params index: {index} (pc={pc}, available={available})")]
    InvalidVirtualDataDocumentLookupParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid comprehension start params index: {index} (pc={pc}, available={available})")]
    InvalidComprehensionBeginParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid loop params index: {index} (pc={pc}, available={available})")]
    InvalidLoopParams {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid rule index: {rule_index:?} (pc={pc})")]
    InvalidRuleIndex {
        rule_index: DiagnosticValue,
        pc: usize,
    },

    #[error("Invalid rule tree entry: {value:?} (pc={pc})")]
    InvalidRuleTreeEntry { value: DiagnosticValue, pc: usize },

    #[error("Builtin function expects exactly {expected} arguments, got {actual} (pc={pc})")]
    BuiltinArgumentMismatch {
        expected: u16,
        actual: usize,
        pc: usize,
    },

    #[error("Builtin function not resolved: {} (pc={pc})", bounded(format_args!("{name}")))]
    BuiltinNotResolved { name: String, pc: usize },

    #[error("Cannot add {left:?} and {right:?} (pc={pc})")]
    InvalidAddition {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("Cannot subtract {left:?} and {right:?} (pc={pc})")]
    InvalidSubtraction {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("Cannot multiply {left:?} and {right:?} (pc={pc})")]
    InvalidMultiplication {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("Cannot divide {left:?} and {right:?} (pc={pc})")]
    InvalidDivision {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("modulo on floating-point number (left={left:?}, right={right:?}, pc={pc})")]
    ModuloOnFloat {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("Cannot modulo {left:?} and {right:?} (pc={pc})")]
    InvalidModulo {
        left: DiagnosticValue,
        right: DiagnosticValue,
        pc: usize,
    },

    #[error("Cannot iterate over {value:?} (pc={pc})")]
    InvalidIteration { value: DiagnosticValue, pc: usize },

    #[error("HostAwait executed but no response provided for destination register {dest} (id: {identifier:?}, pc={pc})")]
    HostAwaitResponseMissing {
        dest: u8,
        identifier: DiagnosticValue,
        pc: usize,
    },

    #[error("Assertion failed (pc={pc})")]
    AssertionFailed { pc: usize },

    #[error("Rule-data conflict: {} (pc={pc})", bounded(format_args!("{message}")))]
    RuleDataConflict { message: String, pc: usize },

    #[error("Arithmetic error: {} (pc={pc})", bounded(format_args!("{message}")))]
    ArithmeticError { message: String, pc: usize },

    #[error("numeric overflow in {operation} (pc={pc})")]
    NumericOverflow { operation: &'static str, pc: usize },

    #[error("Entry point index {index} out of bounds (max: {max_index}, pc={pc})")]
    InvalidEntryPointIndex {
        index: usize,
        max_index: usize,
        pc: usize,
    },

    #[error("Entry point '{}' not found (pc={pc}). Available entry points: {}", bounded(format_args!("{name}")), bounded(format_args!("{available:?}")))]
    EntryPointNotFound {
        name: String,
        available: Vec<String>,
        pc: usize,
    },

    #[error("Entry point PC {pc} >= instruction count {instruction_count} for entry point '{}'", bounded(format_args!("{entry_point}")))]
    EntryPointPcOutOfBounds {
        pc: usize,
        instruction_count: usize,
        entry_point: String,
    },

    #[error("Register count {register_count} below base count {base_count} (pc={pc})")]
    RegisterCountBelowBase {
        register_count: usize,
        base_count: usize,
        pc: usize,
    },

    #[error("Program counter {pc} out of bounds for instruction count {instruction_count}")]
    ProgramCounterOutOfBounds { pc: usize, instruction_count: usize },

    #[error("Rule cache size {cache_size} != rule info count {rule_info_count} (pc={pc})")]
    RuleCacheSizeMismatch {
        cache_size: usize,
        rule_info_count: usize,
        pc: usize,
    },

    #[error(
        "Suspend reason {} is not supported in run-to-completion execution (pc={pc})",
        SuspendDiagnostic(reason)
    )]
    UnsupportedSuspendInRunToCompletion { reason: SuspendReason, pc: usize },

    #[error("Cannot resume VM when execution state is {} (pc={pc})", bounded(format_args!("{state}")))]
    InvalidResumeState { state: String, pc: usize },

    #[error(
        "HostAwait suspension requires a resume value for reason {} (pc={pc})",
        SuspendDiagnostic(reason)
    )]
    MissingResumeValue { reason: SuspendReason, pc: usize },

    #[error(
        "Unexpected resume value supplied for reason {} (pc={pc})",
        SuspendDiagnostic(reason)
    )]
    UnexpectedResumeValue { reason: SuspendReason, pc: usize },

    #[error("Missing execution frame: {context} (pc={pc})")]
    MissingExecutionFrame { context: &'static str, pc: usize },

    #[error("Unhandled instruction variant: {} (pc={pc})", bounded(format_args!("{instruction}")))]
    UnhandledInstruction { instruction: String, pc: usize },

    #[error("Invalid function call params index: {index} (pc={pc}, available={available})")]
    InvalidFunctionCallParamsIndex {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid builtin call params index: {index} (pc={pc}, available={available})")]
    InvalidBuiltinCallParamsIndex {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Invalid builtin info index: {index} (pc={pc}, available={available})")]
    InvalidBuiltinInfoIndex {
        index: u16,
        pc: usize,
        available: usize,
    },

    #[error("Rule frame has no initial PC (pc={pc})")]
    RuleFrameMissingInitialPc { pc: usize },

    #[error("Call rule stack underflow during rule finalization (pc={pc})")]
    CallRuleStackUnderflow { pc: usize },

    #[error("Call rule stack mismatch during rule finalization: expected rule_index {expected}, popped {actual} (pc={pc})")]
    CallRuleStackMismatch {
        expected: u16,
        actual: u16,
        pc: usize,
    },

    #[error("Internal VM error: {} (pc={pc})", bounded(format_args!("{message}")))]
    Internal { message: String, pc: usize },
}

impl core::fmt::Debug for VmError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match *self {
            Self::RuleCallDepthExceeded { .. } => "RuleCallDepthExceeded",
            Self::InstructionLimitExceeded { .. } => "InstructionLimitExceeded",
            Self::TimeLimitExceeded { .. } => "TimeLimitExceeded",
            Self::MemoryLimitExceeded { .. } => "MemoryLimitExceeded",
            Self::ResourceLimitExceeded { .. } => "ResourceLimitExceeded",
            Self::MemoryBudgetExceeded { .. } => "MemoryBudgetExceeded",
            Self::MemoryBudgetUnsupportedInSuspendableExecution { .. } => {
                "MemoryBudgetUnsupportedInSuspendableExecution"
            }
            Self::RegexSizeLimitExceeded { .. } => "RegexSizeLimitExceeded",
            Self::HistoryFeatureDisabled { .. } => "HistoryFeatureDisabled",
            #[cfg(feature = "history")]
            Self::History { .. } => "History",
            #[cfg(feature = "history")]
            Self::HistoryContextMissing { .. } => "HistoryContextMissing",
            #[cfg(feature = "history")]
            Self::HistoryExecutionActive { .. } => "HistoryExecutionActive",
            #[cfg(feature = "history")]
            Self::InvalidHistoryStepParams { .. } => "InvalidHistoryStepParams",
            #[cfg(feature = "history")]
            Self::InvalidHistoryTableIndex { .. } => "InvalidHistoryTableIndex",
            #[cfg(feature = "history")]
            Self::InvalidHistoryRuleIndex { .. } => "InvalidHistoryRuleIndex",
            #[cfg(feature = "history")]
            Self::InvalidHistoryBatchSize { .. } => "InvalidHistoryBatchSize",
            Self::SerializationDepthExceeded { .. } => "SerializationDepthExceeded",
            Self::LiteralIndexOutOfBounds { .. } => "LiteralIndexOutOfBounds",
            Self::RegisterNotObject { .. } => "RegisterNotObject",
            Self::ObjectCreateInvalidTemplate { .. } => "ObjectCreateInvalidTemplate",
            Self::RegisterNotArray { .. } => "RegisterNotArray",
            Self::RegisterNotSet { .. } => "RegisterNotSet",
            Self::RegisterIndexOutOfBounds { .. } => "RegisterIndexOutOfBounds",
            Self::RuleIndexOutOfBounds { .. } => "RuleIndexOutOfBounds",
            Self::RuleInfoMissing { .. } => "RuleInfoMissing",
            Self::InvalidObjectCreateParams { .. } => "InvalidObjectCreateParams",
            Self::InvalidTemplateLiteralIndex { .. } => "InvalidTemplateLiteralIndex",
            Self::InvalidChainedIndexParams { .. } => "InvalidChainedIndexParams",
            Self::InvalidArrayCreateParams { .. } => "InvalidArrayCreateParams",
            Self::InvalidSetCreateParams { .. } => "InvalidSetCreateParams",
            Self::InvalidVirtualDataDocumentLookupParams { .. } => {
                "InvalidVirtualDataDocumentLookupParams"
            }
            Self::InvalidComprehensionBeginParams { .. } => "InvalidComprehensionBeginParams",
            Self::InvalidLoopParams { .. } => "InvalidLoopParams",
            Self::InvalidRuleIndex { .. } => "InvalidRuleIndex",
            Self::InvalidRuleTreeEntry { .. } => "InvalidRuleTreeEntry",
            Self::BuiltinArgumentMismatch { .. } => "BuiltinArgumentMismatch",
            Self::BuiltinNotResolved { .. } => "BuiltinNotResolved",
            Self::InvalidAddition { .. } => "InvalidAddition",
            Self::InvalidSubtraction { .. } => "InvalidSubtraction",
            Self::InvalidMultiplication { .. } => "InvalidMultiplication",
            Self::InvalidDivision { .. } => "InvalidDivision",
            Self::ModuloOnFloat { .. } => "ModuloOnFloat",
            Self::InvalidModulo { .. } => "InvalidModulo",
            Self::InvalidIteration { .. } => "InvalidIteration",
            Self::HostAwaitResponseMissing { .. } => "HostAwaitResponseMissing",
            Self::AssertionFailed { .. } => "AssertionFailed",
            Self::RuleDataConflict { .. } => "RuleDataConflict",
            Self::ArithmeticError { .. } => "ArithmeticError",
            Self::NumericOverflow { .. } => "NumericOverflow",
            Self::InvalidEntryPointIndex { .. } => "InvalidEntryPointIndex",
            Self::EntryPointNotFound { .. } => "EntryPointNotFound",
            Self::EntryPointPcOutOfBounds { .. } => "EntryPointPcOutOfBounds",
            Self::RegisterCountBelowBase { .. } => "RegisterCountBelowBase",
            Self::ProgramCounterOutOfBounds { .. } => "ProgramCounterOutOfBounds",
            Self::RuleCacheSizeMismatch { .. } => "RuleCacheSizeMismatch",
            Self::UnsupportedSuspendInRunToCompletion { .. } => {
                "UnsupportedSuspendInRunToCompletion"
            }
            Self::InvalidResumeState { .. } => "InvalidResumeState",
            Self::MissingResumeValue { .. } => "MissingResumeValue",
            Self::UnexpectedResumeValue { .. } => "UnexpectedResumeValue",
            Self::MissingExecutionFrame { .. } => "MissingExecutionFrame",
            Self::UnhandledInstruction { .. } => "UnhandledInstruction",
            Self::InvalidFunctionCallParamsIndex { .. } => "InvalidFunctionCallParamsIndex",
            Self::InvalidBuiltinCallParamsIndex { .. } => "InvalidBuiltinCallParamsIndex",
            Self::InvalidBuiltinInfoIndex { .. } => "InvalidBuiltinInfoIndex",
            Self::RuleFrameMissingInitialPc { .. } => "RuleFrameMissingInitialPc",
            Self::CallRuleStackUnderflow { .. } => "CallRuleStackUnderflow",
            Self::CallRuleStackMismatch { .. } => "CallRuleStackMismatch",
            Self::Internal { .. } => "Internal",
        };
        f.debug_struct(name)
            .field("message", &alloc::format!("{self}"))
            .finish()
    }
}

struct SuspendDiagnostic<'a>(&'a SuspendReason);

impl core::fmt::Display for SuspendDiagnostic<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self.0 {
            SuspendReason::HostAwait {
                dest,
                ref argument,
                ref identifier,
            } => write!(
                f,
                "HostAwait {{ dest: {dest}, argument: {}, identifier: {} }}",
                argument.diagnostic(),
                identifier.diagnostic()
            ),
            SuspendReason::SuspendInstruction => f.write_str("SuspendInstruction"),
            SuspendReason::Breakpoint { pc } => write!(f, "Breakpoint {{ pc: {pc} }}"),
            SuspendReason::Step => f.write_str("Step"),
            SuspendReason::InstructionLimit => f.write_str("InstructionLimit"),
            SuspendReason::External => f.write_str("External"),
        }
    }
}

impl VmError {
    pub(super) const fn from_limit(error: crate::LimitError, pc: usize) -> Self {
        use crate::LimitError;
        match error {
            LimitError::TimeLimitExceeded { elapsed, limit } => {
                Self::TimeLimitExceeded { elapsed, limit, pc }
            }
            LimitError::MemoryLimitExceeded { usage, limit } => {
                Self::MemoryLimitExceeded { usage, limit, pc }
            }
            LimitError::ResourceLimitExceeded { used, limit } => {
                Self::ResourceLimitExceeded { used, limit, pc }
            }
            LimitError::RegexSizeLimitExceeded { limit } => {
                Self::RegexSizeLimitExceeded { limit, pc }
            }
            LimitError::SerializationDepthExceeded { limit } => {
                Self::SerializationDepthExceeded { limit, pc }
            }
        }
    }
}

impl From<anyhow::Error> for VmError {
    fn from(err: anyhow::Error) -> Self {
        // Preserve LimitError identity so that resource-limit violations are
        // never silently swallowed to Undefined in non-strict mode.
        // Note: pc is set to 0 because this conversion lacks instruction context.
        // The error message itself (which includes the limit value) provides
        // sufficient diagnostic information for users.
        if let Some(limit_err) = err.downcast_ref::<crate::LimitError>() {
            return Self::from_limit(*limit_err, 0);
        }
        if let Some(overflow) = err.downcast_ref::<crate::number::NumericOverflowError>() {
            return VmError::NumericOverflow {
                operation: overflow.operation(),
                pc: 0,
            };
        }
        VmError::ArithmeticError {
            message: alloc::format!("{}", bounded(format_args!("{err}"))),
            pc: 0,
        }
    }
}

pub type Result<T> = core::result::Result<T, VmError>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Value;
    use alloc::{format, string::ToString as _, vec};

    #[test]
    fn error_diagnostics_bound_shared_values_and_strings() {
        let value = (0..12).fold(Value::Null, |value, _| {
            Value::from(vec![value.clone(), value])
        });
        let message = "\u{20ac}".repeat(10_000);
        let reason = SuspendReason::HostAwait {
            dest: 0,
            argument: value.clone(),
            identifier: Value::from(message.clone()),
        };
        for error in [
            VmError::InvalidAddition {
                left: value.into(),
                right: Value::from(message.clone()).into(),
                pc: 7,
            },
            VmError::UnsupportedSuspendInRunToCompletion {
                reason: reason.clone(),
                pc: 7,
            },
            VmError::MissingResumeValue {
                reason: reason.clone(),
                pc: 7,
            },
            VmError::UnexpectedResumeValue { reason, pc: 7 },
            VmError::EntryPointNotFound {
                name: message.clone(),
                available: vec![message.clone(); 100],
                pc: 7,
            },
            VmError::ArithmeticError {
                message: message.clone(),
                pc: 7,
            },
        ] {
            for text in [
                error.to_string(),
                format!("{error:?}"),
                format!("{error:#?}"),
            ] {
                assert!(text.contains("pc=7"));
                assert!(text.len() < 1024);
            }
        }
        let converted = VmError::from(anyhow::anyhow!("{message}"));
        assert!(
            matches!(converted, VmError::ArithmeticError { message: converted_message, .. } if converted_message.len() <= 259)
        );
    }

    #[test]
    fn error_debug_escapes_embedded_nul() {
        let error = VmError::ArithmeticError {
            message: String::from("invalid address: \0"),
            pc: 7,
        };
        for text in [format!("{error:?}"), format!("{error:#?}")] {
            assert!(!text.contains('\0'));
            assert!(text.contains("\\0"));
        }
    }
}

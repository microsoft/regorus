// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use crate::rvm::instructions::FunctionCallParams;
use crate::rvm::program::{RuleInfo, RuleType};
use crate::value::Value;
use alloc::format;
use alloc::vec::Vec;
use core::convert::TryFrom as _;
use core::mem;

use super::context::CallRuleContext;
use super::errors::{Result, VmError};
use super::execution_model::{
    ExecutionFrame, ExecutionMode, FrameKind, RuleFrameData, RuleFramePhase,
};
use super::machine::RegoVM;

impl RegoVM {
    fn merge_indexed_defaults(base: &mut Value, defaults: Value) {
        if *base == Value::Undefined {
            *base = defaults;
            return;
        }

        let Ok(default_fields) = defaults.as_object() else {
            return;
        };
        let Ok(base_fields) = base.as_object_mut() else {
            return;
        };
        for (key, value) in default_fields {
            if !base_fields.contains_key(key) {
                base_fields.insert(key.clone(), value.clone());
            }
        }
    }

    fn should_skip_default_function_for_undefined_argument(
        &self,
        rule_info: &RuleInfo,
        function_call_params: Option<&FunctionCallParams>,
    ) -> Result<bool> {
        if rule_info.function_info.is_none()
            || (rule_info.default_literal_index.is_none()
                && rule_info.default_entry_point.is_none())
        {
            return Ok(false);
        }

        let Some(params) = function_call_params else {
            // A default-only function is callable only through an invocation.
            // A bare data reference does not supply an argument list and must
            // not execute the function's default value.
            return Ok(true);
        };
        for &arg_register in params.arg_registers() {
            if self.get_register(arg_register)? == &Value::Undefined {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Returns true if the error represents a resource-limit violation that
    /// must never be silently absorbed by rule evaluation.
    pub(super) const fn is_fatal_vm_error(&self, err: &VmError) -> bool {
        self.builtin_limit_exceeded
            || matches!(
                err,
                VmError::TimeLimitExceeded { .. }
                    | VmError::RuleCallDepthExceeded { .. }
                    | VmError::MemoryLimitExceeded { .. }
                    | VmError::MemoryBudgetExceeded { .. }
                    | VmError::RegexSizeLimitExceeded { .. }
                    | VmError::SerializationDepthExceeded { .. }
                    | VmError::InstructionLimitExceeded { .. }
                    | VmError::NumericOverflow { .. }
            )
    }

    /// Returns true for errors that strict builtin handling intentionally
    /// surfaces instead of converting to Undefined.
    pub(super) fn is_strictly_surfaced_builtin_error(err: &VmError) -> bool {
        matches!(
            err,
            VmError::InvalidAddition { .. }
                | VmError::InvalidSubtraction { .. }
                | VmError::InvalidMultiplication { .. }
                | VmError::InvalidDivision { .. }
                | VmError::InvalidModulo { .. }
                | VmError::ModuloOnFloat { .. }
        ) || matches!(
            err,
            VmError::ArithmeticError { message, pc }
                if *pc == 0 || message.starts_with("#undefined:")
        )
    }

    fn strict_error_precedes_runtime_default_common(&self, err: &VmError) -> bool {
        if !self.strict_builtin_errors || !Self::is_strictly_surfaced_builtin_error(err) {
            return false;
        }

        for context in self.call_rule_stack.iter().rev() {
            let Some(rule_info) = self.program.rule_infos.get(usize::from(context.rule_index))
            else {
                continue;
            };

            // Strict errors in a fallback must escape nested rule frames too.
            if context.current_definition_index >= rule_info.definitions.len() {
                return true;
            }
            if rule_info.default_entry_point.is_some() {
                return true;
            }
        }

        false
    }

    /// Restore VM state that was swapped out for rule execution.
    /// Must be called before returning an error from `execute_rule_definitions_common`
    /// to avoid leaving the VM in an inconsistent state.
    fn restore_rule_state(
        &mut self,
        previous_loop_stack: &mut Vec<super::context::LoopContext>,
        previous_comprehension_stack: &mut Vec<super::context::ComprehensionContext>,
    ) {
        if let Some(restored_registers) = self.register_stack.pop() {
            let mut current_register_window = Vec::default();
            mem::swap(&mut current_register_window, &mut self.registers);
            self.return_register_window(current_register_window);
            self.registers = restored_registers;
        }
        mem::swap(&mut self.loop_stack, previous_loop_stack);
        mem::swap(&mut self.comprehension_stack, previous_comprehension_stack);
    }

    pub(super) fn execute_rule_definitions_common(
        &mut self,
        rule_definitions: &[Vec<u32>],
        rule_info: &RuleInfo,
        function_call_params: Option<&FunctionCallParams>,
        #[cfg(feature = "explanations")] call: Option<u64>,
    ) -> Result<(Value, bool)> {
        let mut first_successful_result: Option<Value> = None;
        let mut rule_failed_due_to_inconsistency = false;
        let is_function_call = rule_info.function_info.is_some();
        let result_reg = rule_info.result_reg;

        let num_registers = usize::from(rule_info.num_registers);
        let mut register_window = self.new_register_window();
        register_window.clear();
        register_window.reserve(num_registers);

        register_window.push(Value::Undefined);

        let num_retained_registers = match function_call_params {
            Some(params) => {
                for &arg in params.arg_registers() {
                    register_window.push(self.get_register(arg)?.clone());
                }
                self.checked_add_one(params.arg_count(), "retained function registers")?
            }
            _ => match rule_info.rule_type {
                RuleType::PartialSet | RuleType::PartialObject => 1,
                RuleType::Complete => 0,
            },
        };

        let mut previous_registers = Vec::default();
        mem::swap(&mut previous_registers, &mut self.registers);

        let mut previous_loop_stack = Vec::default();
        mem::swap(&mut previous_loop_stack, &mut self.loop_stack);

        let mut previous_comprehension_stack = Vec::default();
        mem::swap(
            &mut previous_comprehension_stack,
            &mut self.comprehension_stack,
        );

        self.register_stack.push(previous_registers);
        self.registers = register_window;

        'outer: for (def_idx, definition_bodies) in rule_definitions.iter().enumerate() {
            for (body_entry_point_idx, body_entry_point) in definition_bodies.iter().enumerate() {
                if let Some(ctx) = self.call_rule_stack.last_mut() {
                    ctx.current_body_index = body_entry_point_idx;
                    ctx.current_definition_index = def_idx;
                }

                self.registers
                    .resize(num_retained_registers, Value::Undefined);
                self.registers.resize(num_registers, Value::Undefined);
                // A body that failed with an error inside a loop or
                // comprehension leaves its entries behind.
                self.loop_stack.clear();
                self.comprehension_stack.clear();
                #[cfg(feature = "explanations")]
                if self.pe.is_some() {
                    self.pe_body_start();
                }

                if let Some(destructuring_entry_point) =
                    rule_info.destructuring_blocks.get(def_idx).and_then(|x| *x)
                {
                    #[cfg(feature = "explanations")]
                    let outer_parameters = self
                        .explain_enabled()
                        .then(|| self.explain_enter_parameters());
                    let destructuring_result = self.jump_to(destructuring_entry_point);
                    #[cfg(feature = "explanations")]
                    if let Some(outer) = outer_parameters {
                        self.explain_leave_parameters(outer);
                    }
                    match destructuring_result {
                        Ok(_result) => {}
                        Err(e) if self.is_fatal_vm_error(&e) => {
                            self.restore_rule_state(
                                &mut previous_loop_stack,
                                &mut previous_comprehension_stack,
                            );
                            return Err(e);
                        }
                        Err(_e) => {
                            continue 'outer;
                        }
                    }
                }

                let body_result = self.jump_to(*body_entry_point);
                #[cfg(feature = "explanations")]
                if self.explain_enabled() {
                    match body_result {
                        Ok(_) => self.explain_body_end(
                            true,
                            (matches!(rule_info.rule_type, RuleType::Complete) || is_function_call)
                                .then_some(result_reg),
                        ),
                        Err(ref e) if !self.is_fatal_vm_error(e) => {
                            // An error inside a loop or comprehension leaves
                            // its entries, which would misplace the body end.
                            self.loop_stack.clear();
                            self.comprehension_stack.clear();
                            self.explain_body_end(false, None);
                        }
                        Err(_) => {}
                    }
                }
                match body_result {
                    Ok(_) => {
                        #[cfg(feature = "explanations")]
                        if self.pe.is_some() {
                            self.pe_body_succeeded(result_reg);
                        }
                        if matches!(rule_info.rule_type, RuleType::Complete) || is_function_call {
                            let current_result = self.get_register(result_reg)?.clone();
                            if current_result != Value::Undefined {
                                if let Some(ref expected) = first_successful_result {
                                    if *expected != current_result {
                                        rule_failed_due_to_inconsistency = true;
                                        self.set_register(result_reg, Value::Undefined)?;
                                        break;
                                    }
                                } else {
                                    first_successful_result = Some(current_result.clone());
                                    // All definitions produce the same static value;
                                    // no need to verify consistency with the rest.
                                    if rule_info.early_exit_on_first_success {
                                        break 'outer;
                                    }
                                }
                            }
                        }

                        // Independent bodies of partial rules accumulate their
                        // contributions. `else` bodies (and all complete/function
                        // rules) preserve first-success semantics.
                        let next_is_else = rule_info
                            .else_bodies
                            .get(def_idx)
                            .and_then(|bodies| {
                                body_entry_point_idx
                                    .checked_add(1)
                                    .and_then(|next_idx| bodies.get(next_idx))
                            })
                            .copied()
                            .unwrap_or(false);
                        if !matches!(
                            rule_info.rule_type,
                            RuleType::PartialSet | RuleType::PartialObject
                        ) || next_is_else
                        {
                            break;
                        }
                    }
                    Err(e) if self.is_fatal_vm_error(&e) => {
                        self.restore_rule_state(
                            &mut previous_loop_stack,
                            &mut previous_comprehension_stack,
                        );
                        return Err(e);
                    }
                    Err(e) if self.strict_error_precedes_runtime_default_common(&e) => {
                        // Strict errors from an ordinary definition must not be
                        // mistaken for an undefined result that activates the
                        // runtime default.
                        self.restore_rule_state(
                            &mut previous_loop_stack,
                            &mut previous_comprehension_stack,
                        );
                        return Err(e);
                    }
                    Err(_e) => {}
                }
            }

            if rule_failed_due_to_inconsistency {
                break;
            }
        }

        let mut final_result = if rule_failed_due_to_inconsistency {
            Value::Undefined
        } else if let Some(successful_result) = first_successful_result {
            successful_result
        } else {
            self.get_register(result_reg)?.clone()
        };

        let can_apply_indexed_default = rule_info.default_is_indexed
            && !rule_failed_due_to_inconsistency
            && matches!(final_result, Value::Undefined | Value::Object(_));
        let can_apply_complete_default = !rule_info.default_is_indexed
            && final_result == Value::Undefined
            && !rule_failed_due_to_inconsistency
            && matches!(rule_info.rule_type, RuleType::Complete);
        if can_apply_indexed_default || can_apply_complete_default {
            if let Some(default_entry_point) = rule_info.default_entry_point {
                self.registers
                    .resize(num_retained_registers, Value::Undefined);
                self.registers.resize(num_registers, Value::Undefined);
                self.set_register(result_reg, Value::Undefined)?;
                self.loop_stack.clear();
                self.comprehension_stack.clear();
                if let Some(context) = self.call_rule_stack.last_mut() {
                    context.current_definition_index = rule_definitions.len();
                    context.current_body_index = 0;
                }
                match self.jump_to(default_entry_point) {
                    Ok(value) => {
                        #[cfg(feature = "explanations")]
                        if self.explain_enabled() && value != Value::Undefined {
                            self.explain_call_default(call);
                        }
                        if rule_info.default_is_indexed {
                            Self::merge_indexed_defaults(&mut final_result, value);
                        } else {
                            final_result = value;
                        }
                    }
                    Err(error)
                        if self.is_fatal_vm_error(&error)
                            || (self.strict_builtin_errors
                                && Self::is_strictly_surfaced_builtin_error(&error)) =>
                    {
                        self.restore_rule_state(
                            &mut previous_loop_stack,
                            &mut previous_comprehension_stack,
                        );
                        return Err(error);
                    }
                    Err(_) => {}
                }
            } else if let Some(default_literal_index) = rule_info.default_literal_index {
                if let Some(value) = self
                    .program
                    .literals
                    .get(usize::from(default_literal_index))
                    .cloned()
                {
                    #[cfg(feature = "explanations")]
                    if self.explain_enabled() {
                        self.explain_call_default(call);
                    }
                    if rule_info.default_is_indexed {
                        Self::merge_indexed_defaults(&mut final_result, value);
                    } else {
                        final_result = value;
                    }
                }
            }
        }

        if let Some(restored_registers) = self.register_stack.pop() {
            let mut current_register_window = Vec::default();
            mem::swap(&mut current_register_window, &mut self.registers);
            self.return_register_window(current_register_window);

            self.registers = restored_registers;
        }

        self.loop_stack = previous_loop_stack;
        self.comprehension_stack = previous_comprehension_stack;

        Ok((final_result, rule_failed_due_to_inconsistency))
    }

    #[cfg_attr(not(feature = "explanations"), inline(always))]
    pub(super) fn execute_call_rule_common(
        &mut self,
        dest: u8,
        rule_index: u16,
        function_call_params: Option<&FunctionCallParams>,
    ) -> Result<()> {
        // Leave invalid-index diagnostics to the evaluator.
        #[cfg(feature = "explanations")]
        let call = if self.explain_enabled() && usize::from(rule_index) < self.rule_cache.len() {
            self.explain_begin_call(rule_index)?
        } else {
            None
        };
        let result = self.execute_call_rule_common_inner(
            dest,
            rule_index,
            function_call_params,
            #[cfg(feature = "explanations")]
            call,
        );
        #[cfg(feature = "explanations")]
        if let Some(id) = call {
            let value = result
                .as_ref()
                .ok()
                .and_then(|&()| self.registers.get(usize::from(dest)))
                .cloned();
            self.explain_end_call(id, value.as_ref());
        }
        result
    }

    fn execute_call_rule_common_inner(
        &mut self,
        dest: u8,
        rule_index: u16,
        function_call_params: Option<&FunctionCallParams>,
        #[cfg(feature = "explanations")] call: Option<u64>,
    ) -> Result<()> {
        let rule_idx = usize::from(rule_index);

        if rule_idx >= self.rule_cache.len() {
            return Err(VmError::RuleIndexOutOfBounds {
                index: rule_index,
                pc: self.pc,
                available: self.rule_cache.len(),
            });
        }

        let rule_info = self
            .program
            .rule_infos
            .get(rule_idx)
            .ok_or(VmError::RuleInfoMissing {
                index: rule_index,
                pc: self.pc,
                available: self.program.rule_infos.len(),
            })?
            .clone();

        let is_function_rule = rule_info.function_info.is_some();
        if self
            .should_skip_default_function_for_undefined_argument(&rule_info, function_call_params)?
        {
            self.set_register(dest, Value::Undefined)?;
            return Ok(());
        }

        if !is_function_rule {
            let (ref computed, ref cached_result) =
                *self
                    .rule_cache
                    .get(rule_idx)
                    .ok_or(VmError::RuleIndexOutOfBounds {
                        index: rule_index,
                        pc: self.pc,
                        available: self.rule_cache.len(),
                    })?;
            if *computed {
                self.set_register(dest, cached_result.clone())?;
                return Ok(());
            }
        }

        let rule_type = rule_info.rule_type.clone();
        let rule_definitions = rule_info.definitions.clone();

        if rule_definitions.is_empty() && rule_info.default_entry_point.is_none() {
            // No compiled definitions — check for a default value before returning Undefined.
            // Default-only rules (e.g., `default deny := true`) have no body definitions
            // but their default value was evaluated at compile time and stored as a literal.
            let result = rule_info
                .default_literal_index
                .and_then(|idx| self.program.literals.get(usize::from(idx)).cloned())
                .unwrap_or(Value::Undefined);
            #[cfg(feature = "explanations")]
            if self.explain_enabled()
                && rule_info
                    .default_literal_index
                    .and_then(|idx| self.program.literals.get(usize::from(idx)))
                    .is_some()
            {
                self.explain_call_default(call);
            }
            if !is_function_rule {
                let available = self.rule_cache.len();
                let entry =
                    self.rule_cache
                        .get_mut(rule_idx)
                        .ok_or(VmError::RuleIndexOutOfBounds {
                            index: rule_index,
                            pc: self.pc,
                            available,
                        })?;
                *entry = (true, result.clone());
            }
            self.set_register(dest, result)?;
            return Ok(());
        }

        // Explicit suspendable frames do not retain native dispatch frames.
        const MAX_SUPPORTED_NATIVE_RULE_DEPTH: usize = 17;
        if self.max_native_rule_call_depth > MAX_SUPPORTED_NATIVE_RULE_DEPTH {
            return Err(VmError::RuleCallDepthExceeded {
                limit: MAX_SUPPORTED_NATIVE_RULE_DEPTH,
                pc: self.pc,
            });
        }
        if self.register_stack.len() >= self.max_native_rule_call_depth {
            return Err(VmError::RuleCallDepthExceeded {
                limit: self.max_native_rule_call_depth,
                pc: self.pc,
            });
        }
        #[cfg(feature = "explanations")]
        if self.explain_enabled() {
            self.explain_rule_call();
        }
        self.call_rule_stack.push(CallRuleContext {
            return_pc: self.pc,
            dest_reg: dest,
            result_reg: rule_info.result_reg,
            rule_index,
            rule_type: rule_type.clone(),
            current_definition_index: 0,
            current_body_index: 0,
        });

        let execution_result = self.execute_rule_definitions_common(
            &rule_definitions,
            &rule_info,
            function_call_params,
            #[cfg(feature = "explanations")]
            call,
        );

        let call_context = self.call_rule_stack.pop();
        // A cleanup diagnostic must not replace a fatal execution error.
        let (final_result, rule_failed_due_to_inconsistency) = execution_result?;
        let call_context = call_context.ok_or(VmError::CallRuleStackUnderflow { pc: self.pc })?;
        // Stack discipline: the context we just popped must belong to the
        // rule we are finalizing. A mismatch indicates a missing push or an
        // extra pop somewhere in this rule's execution and would otherwise
        // silently restore the wrong return_pc / rule_type. Surface as a
        // typed VmError so the contract holds the same in debug and release
        // builds (avoiding FFI poisoning via a debug-only panic).
        if rule_index != call_context.rule_index {
            return Err(VmError::CallRuleStackMismatch {
                expected: rule_index,
                actual: call_context.rule_index,
                pc: self.pc,
            });
        }
        self.pc = call_context.return_pc;
        self.set_register(dest, Value::Undefined)?;

        let result_from_rule = if !rule_failed_due_to_inconsistency {
            final_result
        } else {
            Value::Undefined
        };

        self.set_register(dest, result_from_rule.clone())?;

        if self.get_register(dest)? == &Value::Undefined && !rule_failed_due_to_inconsistency {
            match call_context.rule_type {
                RuleType::PartialSet => {
                    self.set_register(dest, Value::new_set())?;
                }
                RuleType::PartialObject => {
                    self.set_register(dest, Value::new_object())?;
                }
                RuleType::Complete => {
                    if let Some(rule_metadata) = self
                        .program
                        .rule_infos
                        .get(usize::from(call_context.rule_index))
                    {
                        if let Some(default_literal_index) = rule_metadata.default_literal_index {
                            if let Some(default_value) = self
                                .program
                                .literals
                                .get(usize::from(default_literal_index))
                                .cloned()
                            {
                                #[cfg(feature = "explanations")]
                                if self.explain_enabled() {
                                    self.explain_call_default(call);
                                }
                                self.set_register(dest, default_value)?;
                            }
                        }
                    }
                }
            }
        }

        let final_value = self.get_register(dest)?.clone();
        if !is_function_rule {
            let available = self.rule_cache.len();
            let entry = self
                .rule_cache
                .get_mut(rule_idx)
                .ok_or(VmError::RuleIndexOutOfBounds {
                    index: rule_index,
                    pc: self.pc,
                    available,
                })?;
            *entry = (true, final_value.clone());
        }
        Ok(())
    }
    pub(super) fn execute_call_rule(&mut self, dest: u8, rule_index: u16) -> Result<()> {
        match self.execution_mode {
            ExecutionMode::RunToCompletion => self.execute_call_rule_common(dest, rule_index, None),
            ExecutionMode::Suspendable => {
                self.execute_call_rule_suspendable(dest, rule_index, None)
            }
        }
    }

    pub(super) fn execute_call_rule_suspendable(
        &mut self,
        dest: u8,
        rule_index: u16,
        function_call_params: Option<&FunctionCallParams>,
    ) -> Result<()> {
        let rule_idx = usize::from(rule_index);

        if rule_idx >= self.rule_cache.len() {
            return Err(VmError::RuleIndexOutOfBounds {
                index: rule_index,
                pc: self.pc,
                available: self.rule_cache.len(),
            });
        }

        let rule_info = self
            .program
            .rule_infos
            .get(rule_idx)
            .ok_or(VmError::RuleInfoMissing {
                index: rule_index,
                pc: self.pc,
                available: self.program.rule_infos.len(),
            })?
            .clone();

        let is_function_rule = rule_info.function_info.is_some();
        if self
            .should_skip_default_function_for_undefined_argument(&rule_info, function_call_params)?
        {
            self.set_register(dest, Value::Undefined)?;
            return Ok(());
        }

        #[cfg(feature = "explanations")]
        let call = if self.explain_enabled() {
            self.explain_begin_call(rule_index)?
        } else {
            None
        };

        if !is_function_rule {
            let (ref computed, ref cached_result) =
                *self
                    .rule_cache
                    .get(rule_idx)
                    .ok_or(VmError::RuleIndexOutOfBounds {
                        index: rule_index,
                        pc: self.pc,
                        available: self.rule_cache.len(),
                    })?;
            if *computed {
                self.set_register(dest, cached_result.clone())?;
                return Ok(());
            }
        }

        if rule_info.definitions.is_empty() && rule_info.default_entry_point.is_none() {
            // No compiled definitions — check for a default value before returning Undefined.
            let result = rule_info
                .default_literal_index
                .and_then(|idx| self.program.literals.get(usize::from(idx)).cloned())
                .unwrap_or(Value::Undefined);
            #[cfg(feature = "explanations")]
            if self.explain_enabled()
                && rule_info
                    .default_literal_index
                    .and_then(|idx| self.program.literals.get(usize::from(idx)))
                    .is_some()
            {
                self.explain_call_default(call);
            }
            if !is_function_rule {
                let available = self.rule_cache.len();
                let entry =
                    self.rule_cache
                        .get_mut(rule_idx)
                        .ok_or(VmError::RuleIndexOutOfBounds {
                            index: rule_index,
                            pc: self.pc,
                            available,
                        })?;
                *entry = (true, result.clone());
            }
            let dest_index = usize::from(dest);
            if self.registers.len() <= dest_index {
                let new_len =
                    self.checked_add_one(dest_index, "register capacity for destination")?;
                self.registers.resize(new_len, Value::Undefined);
            }
            #[cfg(feature = "explanations")]
            let captured_result = call.map(|id| (id, result.clone()));
            self.set_register(dest, result)?;
            #[cfg(feature = "explanations")]
            if let Some((id, value)) = captured_result {
                self.explain_end_call(id, Some(&value));
            }
            return Ok(());
        }

        let num_registers = usize::from(rule_info.num_registers);

        let num_retained_registers = match function_call_params {
            Some(params) => {
                self.checked_add_one(params.arg_count(), "retained function registers")?
            }
            None => match rule_info.rule_type {
                RuleType::PartialSet | RuleType::PartialObject => 1,
                RuleType::Complete => 0,
            },
        };

        let mut register_window = self.new_register_window();
        register_window.clear();
        register_window.reserve(num_registers);
        register_window.push(Value::Undefined);

        if let Some(params) = function_call_params {
            for &arg in params.arg_registers() {
                register_window.push(self.get_register(arg)?.clone());
            }
        }

        let mut saved_registers = Vec::default();
        mem::swap(&mut saved_registers, &mut self.registers);
        self.registers = register_window;

        let mut saved_loop_stack = Vec::default();
        mem::swap(&mut saved_loop_stack, &mut self.loop_stack);

        let mut saved_comprehension_stack = Vec::default();
        mem::swap(
            &mut saved_comprehension_stack,
            &mut self.comprehension_stack,
        );

        self.loop_stack.clear();
        self.comprehension_stack.clear();

        self.call_rule_stack.push(CallRuleContext {
            return_pc: self.pc,
            dest_reg: dest,
            result_reg: rule_info.result_reg,
            rule_index,
            rule_type: rule_info.rule_type.clone(),
            current_definition_index: 0,
            current_body_index: 0,
        });

        let mut frame_data = RuleFrameData {
            #[cfg(feature = "explanations")]
            explain_call: call,
            return_pc: self.pc,
            dest_reg: dest,
            rule_index,
            current_definition_index: 0,
            current_body_index: 0,
            total_definitions: rule_info.definitions.len(),
            phase: RuleFramePhase::Initializing,
            accumulated_result: None,
            any_body_succeeded: false,
            rule_failed_due_to_inconsistency: false,
            default_evaluated: false,
            default_base_result: None,
            rule_type: rule_info.rule_type.clone(),
            result_reg: rule_info.result_reg,
            is_function_rule,
            num_registers,
            num_retained_registers,
            saved_registers,
            saved_loop_stack,
            saved_comprehension_stack,
        };

        let initial_pc = self
            .prepare_rule_frame_initial_pc(&mut frame_data, &rule_info)?
            .ok_or(VmError::RuleFrameMissingInitialPc { pc: self.pc })?;

        let frame = ExecutionFrame::new(initial_pc, FrameKind::Rule(frame_data));
        self.execution_stack.push(frame);

        Ok(())
    }

    pub(super) fn execute_rule_init(&mut self, result_reg: u8, _rule_index: u16) -> Result<()> {
        let current_ctx = self
            .call_rule_stack
            .last_mut()
            .ok_or(VmError::CallRuleStackUnderflow { pc: self.pc })?;
        current_ctx.result_reg = result_reg;
        match current_ctx.rule_type {
            RuleType::Complete => {
                self.set_register(result_reg, Value::Undefined)?;
            }
            RuleType::PartialSet => {
                if current_ctx.current_definition_index == 0 && current_ctx.current_body_index == 0
                {
                    self.set_register(result_reg, Value::new_set())?;
                }
            }
            RuleType::PartialObject => {
                if current_ctx.current_definition_index == 0 && current_ctx.current_body_index == 0
                {
                    self.set_register(result_reg, Value::new_object())?;
                }
            }
        }
        Ok(())
    }

    pub(super) const fn execute_rule_return(&mut self) -> Result<()> {
        let _ = self;
        Ok(())
    }

    fn prepare_rule_frame_initial_pc(
        &mut self,
        frame_data: &mut RuleFrameData,
        rule_info: &RuleInfo,
    ) -> Result<Option<usize>> {
        frame_data.current_definition_index = 0;
        frame_data.current_body_index = 0;
        frame_data.phase = RuleFramePhase::Initializing;
        self.rule_frame_schedule_segment(frame_data, rule_info)
    }

    fn rule_frame_schedule_segment(
        &mut self,
        frame_data: &mut RuleFrameData,
        rule_info: &RuleInfo,
    ) -> Result<Option<usize>> {
        if frame_data.rule_failed_due_to_inconsistency {
            frame_data.phase = RuleFramePhase::Finalizing;
            return Ok(None);
        }

        while frame_data.current_definition_index < frame_data.total_definitions {
            let definition_bodies = match rule_info
                .definitions
                .get(frame_data.current_definition_index)
            {
                Some(bodies) => bodies,
                None => {
                    frame_data.current_definition_index = frame_data.total_definitions;
                    break;
                }
            };

            if frame_data.current_body_index < definition_bodies.len() {
                if let Some(ctx) = self.call_rule_stack.last_mut() {
                    ctx.current_definition_index = frame_data.current_definition_index;
                    ctx.current_body_index = frame_data.current_body_index;
                }

                self.registers
                    .resize(frame_data.num_retained_registers, Value::Undefined);
                self.registers
                    .resize(frame_data.num_registers, Value::Undefined);

                if let Some(destructuring_entry_point) = rule_info
                    .destructuring_blocks
                    .get(frame_data.current_definition_index)
                    .and_then(|opt| *opt)
                {
                    frame_data.phase = RuleFramePhase::ExecutingDestructuring;
                    let next_pc =
                        self.convert_pc(destructuring_entry_point, "destructuring entry point")?;
                    return Ok(Some(next_pc));
                }

                if let Some(&body_entry_point) =
                    definition_bodies.get(frame_data.current_body_index)
                {
                    frame_data.phase = RuleFramePhase::ExecutingBody;
                    let next_pc = self.convert_pc(body_entry_point, "rule body entry point")?;
                    return Ok(Some(next_pc));
                }

                self.increment_counter(
                    &mut frame_data.current_definition_index,
                    "rule definition index",
                )?;
                frame_data.current_body_index = 0;
            } else {
                self.increment_counter(
                    &mut frame_data.current_definition_index,
                    "rule definition index",
                )?;
                frame_data.current_body_index = 0;
            }
        }

        let has_defined_result = frame_data
            .accumulated_result
            .as_ref()
            .is_some_and(|value| *value != Value::Undefined)
            || self
                .registers
                .get(usize::from(frame_data.result_reg))
                .is_some_and(|value| *value != Value::Undefined);
        let current_result = frame_data
            .accumulated_result
            .clone()
            .or_else(|| {
                self.registers
                    .get(usize::from(frame_data.result_reg))
                    .cloned()
            })
            .unwrap_or(Value::Undefined);
        let can_apply_indexed_default = rule_info.default_is_indexed
            && !frame_data.rule_failed_due_to_inconsistency
            && matches!(current_result, Value::Undefined | Value::Object(_));
        let can_apply_complete_default = !rule_info.default_is_indexed
            && !has_defined_result
            && matches!(frame_data.rule_type, RuleType::Complete);
        if !frame_data.default_evaluated
            && !frame_data.rule_failed_due_to_inconsistency
            && (can_apply_indexed_default || can_apply_complete_default)
        {
            if let Some(default_entry_point) = rule_info.default_entry_point {
                frame_data.default_evaluated = true;
                if rule_info.default_is_indexed {
                    frame_data.default_base_result = Some(current_result);
                }
                let register_count = frame_data
                    .num_registers
                    .max(frame_data.num_retained_registers);
                self.registers
                    .resize(frame_data.num_retained_registers, Value::Undefined);
                self.registers.resize(register_count, Value::Undefined);
                self.set_register(frame_data.result_reg, Value::Undefined)?;
                if let Some(ctx) = self.call_rule_stack.last_mut() {
                    ctx.current_definition_index = frame_data.total_definitions;
                    ctx.current_body_index = 0;
                }
                frame_data.phase = RuleFramePhase::ExecutingDefault;
                let next_pc = self.convert_pc(default_entry_point, "default entry point")?;
                return Ok(Some(next_pc));
            }
        }

        frame_data.phase = RuleFramePhase::Finalizing;
        Ok(None)
    }

    fn rule_frame_after_destructuring_success(
        &mut self,
        frame_data: &mut RuleFrameData,
        rule_info: &RuleInfo,
    ) -> Result<Option<usize>> {
        frame_data.phase = RuleFramePhase::ExecutingBody;
        let definition_bodies = match rule_info
            .definitions
            .get(frame_data.current_definition_index)
        {
            Some(bodies) => bodies,
            None => {
                frame_data.current_definition_index = frame_data.total_definitions;
                return Ok(None);
            }
        };

        if let Some(&entry_point) = definition_bodies.get(frame_data.current_body_index) {
            let next_pc = self.convert_pc(entry_point, "rule body entry point")?;
            Ok(Some(next_pc))
        } else {
            self.increment_counter(&mut frame_data.current_body_index, "rule body index")?;
            self.rule_frame_schedule_segment(frame_data, rule_info)
        }
    }

    fn rule_frame_after_failure(
        &mut self,
        frame_data: &mut RuleFrameData,
        rule_info: &RuleInfo,
    ) -> Result<Option<usize>> {
        self.increment_counter(&mut frame_data.current_body_index, "rule body index")?;
        self.rule_frame_schedule_segment(frame_data, rule_info)
    }

    fn rule_frame_after_success(
        &mut self,
        frame_data: &mut RuleFrameData,
        rule_info: &RuleInfo,
    ) -> Result<Option<usize>> {
        frame_data.any_body_succeeded = true;

        if matches!(frame_data.rule_type, RuleType::Complete) || frame_data.is_function_rule {
            let current_result = self
                .registers
                .get(usize::from(frame_data.result_reg))
                .cloned()
                .unwrap_or(Value::Undefined);

            if current_result != Value::Undefined {
                if let Some(ref expected) = frame_data.accumulated_result {
                    if *expected != current_result {
                        frame_data.rule_failed_due_to_inconsistency = true;
                        if let Some(result_slot) =
                            self.registers.get_mut(usize::from(frame_data.result_reg))
                        {
                            *result_slot = Value::Undefined;
                        }
                    }
                } else {
                    frame_data.accumulated_result = Some(current_result);
                    // All definitions produce the same static value;
                    // skip remaining definitions.
                    if rule_info.early_exit_on_first_success {
                        frame_data.current_definition_index = frame_data.total_definitions;
                        return self.rule_frame_schedule_segment(frame_data, rule_info);
                    }
                }
            }
        }

        if let Some(definition_bodies) = rule_info
            .definitions
            .get(frame_data.current_definition_index)
        {
            frame_data.current_body_index = definition_bodies.len();
        } else {
            self.increment_counter(&mut frame_data.current_body_index, "rule body index")?;
        }
        self.rule_frame_schedule_segment(frame_data, rule_info)
    }

    pub(super) fn finalize_rule_frame_data(&mut self, frame_data: RuleFrameData) -> Result<Value> {
        let RuleFrameData {
            return_pc,
            dest_reg,
            rule_index,
            accumulated_result,
            rule_failed_due_to_inconsistency,
            rule_type,
            result_reg,
            is_function_rule,
            saved_registers,
            saved_loop_stack,
            saved_comprehension_stack,
            ..
        } = frame_data;

        let rule_idx = usize::from(rule_index);
        let rule_info = self
            .program
            .rule_infos
            .get(rule_idx)
            .ok_or(VmError::RuleInfoMissing {
                index: rule_index,
                pc: self.pc,
                available: self.program.rule_infos.len(),
            })?
            .clone();

        let result_from_rule = if rule_failed_due_to_inconsistency {
            Value::Undefined
        } else if let Some(value) = accumulated_result {
            value
        } else {
            self.registers
                .get(usize::from(result_reg))
                .cloned()
                .unwrap_or(Value::Undefined)
        };

        let mut current_window = Vec::default();
        mem::swap(&mut current_window, &mut self.registers);
        self.return_register_window(current_window);

        self.loop_stack = saved_loop_stack;
        self.comprehension_stack = saved_comprehension_stack;

        let mut parent_registers = saved_registers;
        let dest_idx = usize::from(dest_reg);
        if parent_registers.len() <= dest_idx {
            let new_len = self.checked_add_one(dest_idx, "parent register capacity")?;
            parent_registers.resize(new_len, Value::Undefined);
        }

        {
            let register_count = parent_registers.len();
            let slot =
                parent_registers
                    .get_mut(dest_idx)
                    .ok_or(VmError::RegisterIndexOutOfBounds {
                        index: dest_reg,
                        pc: self.pc,
                        register_count,
                    })?;
            *slot = result_from_rule.clone();
        }

        let needs_default = parent_registers
            .get(dest_idx)
            .is_some_and(|value| *value == Value::Undefined);

        if needs_default && !rule_failed_due_to_inconsistency {
            match rule_type {
                RuleType::PartialSet => {
                    let register_count = parent_registers.len();
                    let slot = parent_registers.get_mut(dest_idx).ok_or(
                        VmError::RegisterIndexOutOfBounds {
                            index: dest_reg,
                            pc: self.pc,
                            register_count,
                        },
                    )?;
                    *slot = Value::new_set();
                }
                RuleType::PartialObject => {
                    let register_count = parent_registers.len();
                    let slot = parent_registers.get_mut(dest_idx).ok_or(
                        VmError::RegisterIndexOutOfBounds {
                            index: dest_reg,
                            pc: self.pc,
                            register_count,
                        },
                    )?;
                    *slot = Value::new_object();
                }
                RuleType::Complete => {
                    if let Some(default_literal_index) = rule_info.default_literal_index {
                        if let Some(default_value) = self
                            .program
                            .literals
                            .get(usize::from(default_literal_index))
                            .cloned()
                        {
                            let register_count = parent_registers.len();
                            let slot = parent_registers.get_mut(dest_idx).ok_or(
                                VmError::RegisterIndexOutOfBounds {
                                    index: dest_reg,
                                    pc: self.pc,
                                    register_count,
                                },
                            )?;
                            *slot = default_value;
                            #[cfg(feature = "explanations")]
                            if self.explain_enabled() {
                                self.explain_call_default(frame_data.explain_call);
                            }
                        }
                    }
                }
            }
        }

        if rule_info.default_is_indexed && !rule_failed_due_to_inconsistency {
            if let Some(default_literal_index) = rule_info.default_literal_index {
                if let Some(default_value) = self
                    .program
                    .literals
                    .get(usize::from(default_literal_index))
                    .cloned()
                {
                    let register_count = parent_registers.len();
                    let slot = parent_registers.get_mut(dest_idx).ok_or(
                        VmError::RegisterIndexOutOfBounds {
                            index: dest_reg,
                            pc: self.pc,
                            register_count,
                        },
                    )?;
                    Self::merge_indexed_defaults(slot, default_value);
                }
            }
        }

        let register_count = parent_registers.len();
        let final_value =
            parent_registers
                .get(dest_idx)
                .cloned()
                .ok_or(VmError::RegisterIndexOutOfBounds {
                    index: dest_reg,
                    pc: self.pc,
                    register_count,
                })?;

        if !is_function_rule {
            let available = self.rule_cache.len();
            let entry = self
                .rule_cache
                .get_mut(rule_idx)
                .ok_or(VmError::RuleIndexOutOfBounds {
                    index: rule_index,
                    pc: self.pc,
                    available,
                })?;
            *entry = (true, final_value.clone());
        }

        self.registers = parent_registers;

        // Underflow here means malformed/poisoned program state; surface as a
        // typed error rather than a debug-only panic so the public load_program
        // contract holds the same in debug and release.
        if self.call_rule_stack.pop().is_none() {
            return Err(VmError::CallRuleStackUnderflow { pc: self.pc });
        }

        self.pc = return_pc;

        #[cfg(feature = "explanations")]
        if let Some(id) = frame_data.explain_call {
            self.explain_end_call(id, Some(&final_value));
        }
        Ok(final_value)
    }

    pub(super) fn handle_rule_break_event(
        &mut self,
        frame_data: &mut RuleFrameData,
    ) -> Result<Option<usize>> {
        let rule_info = self.get_rule_info(frame_data.rule_index)?;
        #[cfg(feature = "explanations")]
        if self.explain_enabled() && frame_data.phase == RuleFramePhase::ExecutingBody {
            let has_result =
                matches!(frame_data.rule_type, RuleType::Complete) || frame_data.is_function_rule;
            self.explain_body_end(true, has_result.then_some(frame_data.result_reg));
        }
        match frame_data.phase {
            RuleFramePhase::ExecutingDestructuring => {
                self.rule_frame_after_destructuring_success(frame_data, &rule_info)
            }
            RuleFramePhase::ExecutingBody => self.rule_frame_after_success(frame_data, &rule_info),
            RuleFramePhase::ExecutingDefault => {
                let result = self
                    .registers
                    .get(usize::from(frame_data.result_reg))
                    .cloned()
                    .unwrap_or(Value::Undefined);
                #[cfg(feature = "explanations")]
                if self.explain_enabled() && result != Value::Undefined {
                    self.explain_call_default(frame_data.explain_call);
                }
                if let Some(mut base) = frame_data.default_base_result.take() {
                    Self::merge_indexed_defaults(&mut base, result);
                    frame_data.accumulated_result = Some(base);
                } else {
                    frame_data.accumulated_result = Some(result);
                }
                frame_data.phase = RuleFramePhase::Finalizing;
                Ok(None)
            }
            RuleFramePhase::Initializing | RuleFramePhase::Finalizing => Ok(None),
        }
    }

    pub(super) fn handle_rule_error_event(
        &mut self,
        frame_data: &mut RuleFrameData,
    ) -> Result<Option<usize>> {
        if matches!(frame_data.phase, RuleFramePhase::ExecutingDefault) {
            if let Some(result) = self.registers.get_mut(usize::from(frame_data.result_reg)) {
                *result = Value::Undefined;
            }
            frame_data.accumulated_result = Some(
                frame_data
                    .default_base_result
                    .take()
                    .unwrap_or(Value::Undefined),
            );
            frame_data.phase = RuleFramePhase::Finalizing;
            return Ok(None);
        }

        let rule_info = self.get_rule_info(frame_data.rule_index)?;
        #[cfg(feature = "explanations")]
        if self.explain_enabled() && frame_data.phase == RuleFramePhase::ExecutingBody {
            self.explain_body_end(false, None);
        }
        self.rule_frame_after_failure(frame_data, &rule_info)
    }

    fn get_rule_info(&self, rule_index: u16) -> Result<RuleInfo> {
        let idx = usize::from(rule_index);
        self.program
            .rule_infos
            .get(idx)
            .cloned()
            .ok_or(VmError::RuleInfoMissing {
                index: rule_index,
                pc: self.pc,
                available: self.program.rule_infos.len(),
            })
    }

    pub(super) fn checked_add_one(&self, value: usize, context: &'static str) -> Result<usize> {
        value
            .checked_add(1)
            .ok_or_else(|| VmError::ArithmeticError {
                message: format!("{context} overflow"),
                pc: self.pc,
            })
    }

    pub(super) fn increment_counter(
        &self,
        counter: &mut usize,
        context: &'static str,
    ) -> Result<()> {
        *counter = self.checked_add_one(*counter, context)?;
        Ok(())
    }

    pub(super) fn convert_pc(&self, value: u32, context: &'static str) -> Result<usize> {
        usize::try_from(value).map_err(|_| VmError::ArithmeticError {
            message: format!("{context} exceeds addressable range"),
            pc: self.pc,
        })
    }
}

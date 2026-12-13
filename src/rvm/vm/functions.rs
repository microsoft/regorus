// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
use crate::builtins;
use crate::value::Value;

use super::errors::{Result, VmError};
use super::execution_model::ExecutionMode;
use super::machine::RegoVM;

impl RegoVM {
    pub(super) fn execute_function_call(&mut self, params_index: u16) -> Result<()> {
        let params = self
            .program
            .instruction_data
            .get_function_call_params(params_index)
            .cloned()
            .ok_or(VmError::InvalidFunctionCallParamsIndex {
                index: params_index,
                pc: self.pc,
                available: self.program.instruction_data.function_call_params.len(),
            })?;
        for &arg_reg in params.arg_registers() {
            if self.get_register(arg_reg)? == &Value::Undefined {
                self.set_register(params.dest, Value::Undefined)?;
                #[cfg(feature = "explanations")]
                // Undefined arguments bypass callee validation, even in malformed bytecode.
                if self.explain_enabled()
                    && self
                        .program
                        .rule_infos
                        .get(usize::from(params.func_rule_index))
                        .is_some_and(|rule| rule.function_info.is_some())
                {
                    if let Some(id) = self.explain_begin_call(params.func_rule_index)? {
                        self.explain_end_call(id, Some(&Value::Undefined));
                    }
                }
                self.memory_check()?;
                return Ok(());
            }
        }

        let call_result = match self.execution_mode {
            ExecutionMode::RunToCompletion => {
                self.execute_call_rule_common(params.dest, params.func_rule_index, Some(&params))
            }
            ExecutionMode::Suspendable => self.execute_call_rule_suspendable(
                params.dest,
                params.func_rule_index,
                Some(&params),
            ),
        };

        call_result?;

        self.memory_check()?;
        Ok(())
    }

    pub(super) fn execute_builtin_call(&mut self, params_index: u16) -> Result<()> {
        let program = self.program.clone();
        let params = program
            .instruction_data
            .get_builtin_call_params(params_index)
            .ok_or(VmError::InvalidBuiltinCallParamsIndex {
                index: params_index,
                pc: self.pc,
                available: program.instruction_data.builtin_call_params.len(),
            })?
            .clone();
        let builtin_info = program.get_builtin_info(params.builtin_index).ok_or(
            VmError::InvalidBuiltinInfoIndex {
                index: params.builtin_index,
                pc: self.pc,
                available: program.builtin_info_table.len(),
            },
        )?;

        let mut args = core::mem::take(&mut self.cached_builtin_args);
        args.clear();
        for &arg_reg in params.arg_registers().iter() {
            let arg_value = self.get_register(arg_reg)?.clone();
            args.push(arg_value);
        }

        let expected_args = builtin_info.num_args;
        let actual_args = args.len();
        if u16::try_from(actual_args).unwrap_or(u16::MAX) != expected_args {
            self.cached_builtin_args = args;
            return Err(VmError::BuiltinArgumentMismatch {
                expected: expected_args,
                actual: actual_args,
                pc: self.pc,
            });
        }

        if args.iter().any(|a| a == &Value::Undefined) {
            self.cached_builtin_args = args;
            self.set_register(params.dest, Value::Undefined)?;
            self.memory_check()?;
            return Ok(());
        }

        // Extract everything we need from program before releasing the borrow.
        let builtin_fn = match program.get_resolved_builtin(params.builtin_index) {
            Some(fcn) => fcn.0,
            None => {
                self.cached_builtin_args = args;
                return Err(VmError::BuiltinNotResolved {
                    name: builtin_info.name.clone(),
                    pc: self.pc,
                });
            }
        };
        let cache_name = builtins::must_cache(builtin_info.name.as_str());
        #[cfg(feature = "regex")]
        let is_globs_match = builtin_info.name == "regex.globs_match";
        drop(program);

        self.ensure_dummy_exprs(args.len())?;
        let dummy_span = self.get_dummy_span()?.clone();
        // Take the dummy_exprs vec out of self so we can pass it to the builtin
        // while still calling &mut self methods afterwards.
        let dummy_exprs = core::mem::take(&mut self.dummy_exprs);

        if let Some(name) = cache_name {
            if let Some(entries) = self.builtins_cache.get(name) {
                for entry in entries {
                    if entry.0.as_slice() == args.as_slice() {
                        let cached = entry.1.clone();
                        self.dummy_exprs = dummy_exprs;
                        self.cached_builtin_args = args;
                        self.set_register(params.dest, cached)?;
                        self.memory_check()?;
                        return Ok(());
                    }
                }
            }
        }

        let builtin_params = dummy_exprs.get(..args.len()).unwrap_or(&[]);
        #[cfg(feature = "regex")]
        let mut vm_limit_error = None;
        #[cfg(feature = "regex")]
        let builtin_result = if is_globs_match {
            builtins::regex::globs_match_with_time_check(
                &dummy_span,
                builtin_params,
                &args,
                self.strict_builtin_errors,
                &mut |units| {
                    if let Err(error) = self.memory_check() {
                        vm_limit_error = Some(error);
                        return Err(builtins::regex::GlobLimitExceeded::interrupted());
                    }
                    if self.execution_timer.accumulate(units) {
                        if let Some(now) = crate::utils::limits::monotonic_now() {
                            self.execution_timer.check_now(now)?;
                        }
                    }
                    Ok(())
                },
            )
        } else {
            builtin_fn(
                &dummy_span,
                builtin_params,
                &args,
                self.strict_builtin_errors,
            )
        };
        #[cfg(not(feature = "regex"))]
        let builtin_result = builtin_fn(
            &dummy_span,
            builtin_params,
            &args,
            self.strict_builtin_errors,
        );
        #[cfg(feature = "regex")]
        if let Some(error) = vm_limit_error {
            self.builtin_limit_exceeded = true;
            self.dummy_exprs = dummy_exprs;
            self.cached_builtin_args = args;
            return Err(error);
        }
        let result = match builtin_result {
            Ok(value) => value,
            // Resource-limit errors must always propagate, even in non-strict
            // mode, to prevent `not builtin(...)` from silently flipping to true.
            Err(e) if crate::interpreter::is_evaluation_limit_error(&e) => {
                self.builtin_limit_exceeded = true;
                self.dummy_exprs = dummy_exprs;
                self.cached_builtin_args = args;
                if let Some(crate::LimitError::TimeLimitExceeded { elapsed, limit }) =
                    e.downcast_ref::<crate::LimitError>()
                {
                    return Err(VmError::TimeLimitExceeded {
                        elapsed: *elapsed,
                        limit: *limit,
                        pc: self.pc,
                    });
                }
                return Err(e.into());
            }
            Err(e) if !self.strict_builtin_errors => {
                #[cfg(feature = "explanations")]
                if self.explain_enabled() {
                    self.explain_builtin_error(params.builtin_index, &args, &e);
                }
                #[cfg(not(feature = "explanations"))]
                let _ = e;
                Value::Undefined
            }
            Err(err) => {
                #[cfg(feature = "explanations")]
                if self.explain_enabled() {
                    self.explain_builtin_error(params.builtin_index, &args, &err);
                }
                self.dummy_exprs = dummy_exprs;
                self.cached_builtin_args = args;
                return Err(err.into());
            }
        };

        // Put dummy_exprs back for reuse.
        self.dummy_exprs = dummy_exprs;

        if let Some(name) = cache_name {
            // Move args into the cache. The now-empty (zero-capacity) Vec is
            // stored back in cached_builtin_args; the next call will re-allocate.
            // This is acceptable because cache inserts are rare (once per unique
            // argument set) while the hot path (cache hit above) reuses the Vec.
            let cache_args = core::mem::take(&mut args);
            self.cached_builtin_args = args;
            self.builtins_cache
                .entry(name)
                .or_default()
                .push((cache_args, result.clone()));
            self.set_register(params.dest, result)?;
        } else {
            self.cached_builtin_args = args;
            self.set_register(params.dest, result)?;
        }

        self.memory_check()?;

        Ok(())
    }
}

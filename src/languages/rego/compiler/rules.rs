// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![allow(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::unwrap_used,
    clippy::shadow_unrelated,
    clippy::as_conversions,
    clippy::unused_trait_names,
    clippy::pattern_type_mismatch
)]

use super::{CompilationContext, Compiler, CompilerError, ContextType, Result, WorklistEntry};
use crate::ast::{Expr, ExprRef, Rule, RuleHead};
use crate::compiler::destructuring_planner::plans::BindingPlan;
use crate::interpreter::Interpreter;
use crate::lexer::Span;
use crate::parser::Parser;
use crate::rvm::program::{Program, RuleType};
use crate::rvm::Instruction;
use crate::utils::{format_string_path, get_path_string};
use crate::Map;
use crate::{CompiledPolicy, Value};
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::sync::Arc;
use alloc::vec::Vec;

impl<'a> Compiler<'a> {
    /// Extract a compile-time constant `Value` from an optional expression.
    /// Returns `Some(Value::Bool(true))` for the implicit-true case (`expr_ref`
    /// is `None`), delegates to `try_eval_const` for actual expressions.
    fn static_value_of_expr(expr_ref: &Option<ExprRef>) -> Option<Value> {
        match expr_ref {
            None => Some(Value::Bool(true)),
            Some(expr) => super::expressions::try_eval_const(expr.as_ref()),
        }
    }

    pub(super) fn compute_rule_type(&self, rule_path: &str) -> Result<RuleType> {
        if !self.policy.inner.rule_paths.contains(rule_path) {
            return Err(CompilerError::General {
                message: format!("no definitions found for rule path '{rule_path}'"),
            }
            .into());
        }
        let Some(definitions) = self.policy.inner.rules.get(rule_path) else {
            // Default-only rules (e.g., `default deny := true`) have no regular definitions
            // in the `rules` map — they only exist in `default_rules`. Treat them as Complete.
            if self.policy.inner.default_rules.contains_key(rule_path) {
                return Ok(RuleType::Complete);
            }
            return Err(CompilerError::General {
                message: format!("no definitions found for rule path '{}'", rule_path),
            }
            .into());
        };

        let rule_types: BTreeSet<RuleType> = definitions
            .iter()
            .map(|def| {
                if let Rule::Spec { head, .. } = def.as_ref() {
                    match head {
                        RuleHead::Set { .. } => RuleType::PartialSet,
                        RuleHead::Compr { refr, assign, .. } => match refr.as_ref() {
                            crate::ast::Expr::RefBrack { .. } if assign.is_some() => {
                                RuleType::PartialObject
                            }
                            crate::ast::Expr::RefBrack { .. } => RuleType::PartialObject,
                            _ => RuleType::Complete,
                        },
                        _ => RuleType::Complete,
                    }
                } else {
                    RuleType::Complete
                }
            })
            .collect();

        if rule_types.len() > 1 {
            return Err(CompilerError::General {
                message: format!(
                    "internal: rule '{}' has multiple types: {:?}",
                    rule_path, rule_types
                ),
            }
            .into());
        }

        rule_types.into_iter().next().ok_or_else(|| {
            CompilerError::RuleTypeNotFound {
                rule_path: rule_path.to_string(),
            }
            .into()
        })
    }

    fn validate_partial_object_shape(&self, refr: &ExprRef) -> Result<()> {
        let Expr::RefBrack {
            refr: prefix,
            index,
            ..
        } = refr.as_ref()
        else {
            return Ok(());
        };

        if Self::has_unsupported_bracket_prefix(prefix) {
            return Err(CompilerError::PartialObjectNestedKeyUnsupported.at(refr.span()));
        }

        if Self::is_simple_literal(index) {
            return Err(CompilerError::PartialObjectConstantKeyUnsupported.at(index.span()));
        }

        Ok(())
    }

    fn has_unsupported_bracket_prefix(expr: &ExprRef) -> bool {
        match expr.as_ref() {
            Expr::RefBrack { refr, index, .. } => {
                !Self::is_string_literal(index) || Self::has_unsupported_bracket_prefix(refr)
            }
            Expr::RefDot { refr, .. } => Self::has_unsupported_bracket_prefix(refr),
            _ => false,
        }
    }

    fn is_string_literal(expr: &ExprRef) -> bool {
        matches!(expr.as_ref(), Expr::String { .. } | Expr::RawString { .. })
    }

    fn is_simple_literal(expr: &ExprRef) -> bool {
        match expr.as_ref() {
            Expr::String { .. }
            | Expr::RawString { .. }
            | Expr::Number { .. }
            | Expr::Bool { .. }
            | Expr::Null { .. } => true,
            // Unary expressions like `-1` are constant literals too.
            Expr::UnaryExpr { expr, .. } => Self::is_simple_literal(expr),
            _ => false,
        }
    }

    pub(super) fn get_or_assign_rule_index(&mut self, rule_path: &str) -> Result<u16> {
        if let Some(&index) = self.rule_index_map.get(rule_path) {
            self.record_rule_dependency(index);
            let current_entry =
                WorklistEntry::new(rule_path.to_string(), self.current_call_stack.clone());
            if current_entry.would_create_recursion(index) {
                let mut chain = Vec::new();
                let mut found_start = false;
                for &rule_index in &self.current_call_stack {
                    if rule_index == index {
                        found_start = true;
                    }
                    if found_start {
                        if let Some((path, _)) = self
                            .rule_index_map
                            .iter()
                            .find(|(_, &mapped_index)| mapped_index == rule_index)
                        {
                            chain.push(path.clone());
                        }
                    }
                }
                chain.push(rule_path.to_string());
                return Err(CompilerError::General {
                    message: format!(
                        "Compile-time recursion detected in rule call chain: {}",
                        chain.join(" -> ")
                    ),
                }
                .into());
            }
            return Ok(index);
        }

        let rule_type = self.compute_rule_type(rule_path)?;
        let index = self.rule_index_map.len() as u16;

        self.rule_index_map.insert(rule_path.to_string(), index);
        self.record_rule_dependency(index);
        let entry = WorklistEntry::new(rule_path.to_string(), self.current_call_stack.clone());
        self.rule_worklist.push(entry);

        while self.rule_definitions.len() <= index as usize {
            self.rule_definitions.push(Vec::new());
        }

        while self.rule_types.len() <= index as usize {
            self.rule_types.push(RuleType::Complete);
        }
        self.rule_types[index as usize] = rule_type;

        while self.rule_definition_function_params.len() <= index as usize {
            self.rule_definition_function_params.push(Vec::new());
        }

        while self.rule_definition_destructuring_patterns.len() <= index as usize {
            self.rule_definition_destructuring_patterns.push(Vec::new());
        }

        while self.rule_function_param_count.len() <= index as usize {
            self.rule_function_param_count.push(None);
        }

        while self.rule_result_registers.len() <= index as usize {
            self.rule_result_registers.push(0);
        }

        Ok(index)
    }

    fn record_rule_dependency(&mut self, index: u16) {
        if let Some(&caller) = self.current_call_stack.last() {
            self.rule_dependencies
                .entry(caller)
                .or_default()
                .insert(index);
        }
    }

    fn validate_rule_dependencies(&self) -> Result<()> {
        let mut completed = BTreeSet::new();
        let mut active = BTreeSet::new();
        for &root in self.rule_index_map.values() {
            let mut pending = alloc::vec![(root, false)];
            while let Some((index, leaving)) = pending.pop() {
                if leaving {
                    active.remove(&index);
                    completed.insert(index);
                } else if !completed.contains(&index) {
                    if !active.insert(index) {
                        let rules: Vec<_> = self
                            .rule_index_map
                            .iter()
                            .filter(|(_, rule_index)| active.contains(rule_index))
                            .map(|(path, _)| path.as_str())
                            .collect();
                        return Err(CompilerError::General {
                            message: format!(
                                "Compile-time recursion detected in rule dependencies: {}",
                                rules.join(", ")
                            ),
                        }
                        .into());
                    }
                    pending.push((index, true));
                    if let Some(dependencies) = self.rule_dependencies.get(&index) {
                        pending.extend(dependencies.iter().rev().map(|&child| (child, false)));
                    }
                }
            }
        }
        Ok(())
    }

    fn find_module_index_for_rule(&self, rule_ref: &crate::ast::NodeRef<Rule>) -> Result<u32> {
        let rule = rule_ref.as_ref();

        for (module_idx, module) in self.policy.get_modules().iter().enumerate() {
            for policy_rule in &module.policy {
                if core::ptr::eq(policy_rule.as_ref(), rule) {
                    return Ok(module_idx as u32);
                }
            }
        }

        Ok(0)
    }

    fn find_module_package_and_index_for_rule(
        &self,
        rule_path: &str,
        rules: &Map<String, Vec<crate::ast::NodeRef<Rule>>>,
    ) -> Result<(String, u32)> {
        if let Some(rule_definitions) = rules.get(rule_path) {
            if let Some(first_rule_ref) = rule_definitions.first() {
                let rule = first_rule_ref.as_ref();

                for (module_index, module) in self.policy.get_modules().iter().enumerate() {
                    for policy_rule in &module.policy {
                        if core::ptr::eq(policy_rule.as_ref(), rule) {
                            let package_path =
                                match get_path_string(&module.package.refr, Some("data")) {
                                    Ok(path) => path,
                                    Err(e) => {
                                        return Err(CompilerError::General {
                                            message: format!(
                                                "Failed to get package path for module: {}",
                                                e
                                            ),
                                        }
                                        .into());
                                    }
                                };
                            return Ok((package_path, module_index as u32));
                        }
                    }
                }
            }
        }

        let package_components = self
            .policy
            .inner
            .rule_path_components
            .get(rule_path)
            .ok_or_else(|| CompilerError::General {
                message: format!("missing components for registered rule path '{rule_path}'"),
            })?;
        let (_, package_parts) =
            package_components
                .split_last()
                .ok_or_else(|| CompilerError::General {
                    message: format!("invalid registered rule path '{rule_path}'"),
                })?;
        let package_refs: Vec<&str> = package_parts.iter().map(String::as_str).collect();
        let package =
            format_string_path(&package_refs).map_err(|error| CompilerError::General {
                message: format!("failed to format package path for '{rule_path}': {error}"),
            })?;
        Ok((package, 0))
    }

    /// Compile from a CompiledPolicy to RVM Program.
    ///
    /// Entry-point names are canonical Rego rule paths. Use bracketed string
    /// components for literal keys that are not identifiers, such as
    /// `data.graph.defUniqueName["1.0.0"].deny`.
    pub fn compile_from_policy(
        policy: &CompiledPolicy,
        entry_points: &[&str],
    ) -> Result<Arc<Program>> {
        Self::compile_from_policy_with_host_await(policy, entry_points, &[])
    }

    /// Compile from a CompiledPolicy to RVM Program with registered host-awaitable builtins.
    pub fn compile_from_policy_with_host_await(
        policy: &CompiledPolicy,
        entry_points: &[&str],
        host_await_builtins: &[(&str, usize)],
    ) -> Result<Arc<Program>> {
        for module in policy.get_modules() {
            for rule in &module.policy {
                if let Rule::Default { value, .. } = rule.as_ref() {
                    Interpreter::check_default_value(value).map_err(|error| {
                        CompilerError::General {
                            message: error.to_string(),
                        }
                    })?;
                }
            }
        }

        let mut compiler = Compiler::with_policy(policy);
        for &(name, arg_count) in host_await_builtins {
            compiler.register_host_await_builtin(name, arg_count)?;
        }
        compiler.current_rule_path = "".to_string();
        let rules = policy.get_rules();
        let max_components = policy
            .inner
            .rule_path_components
            .values()
            .map(Vec::len)
            .max()
            .unwrap_or_default();

        for &entry_point_name in entry_points {
            let instruction_index = compiler.program.instructions.len();
            let result_reg = compiler.alloc_register()?;
            let rule_path = if policy.inner.rule_paths.contains(entry_point_name) {
                entry_point_name.to_string()
            } else {
                let components =
                    Parser::parse_static_path_components(entry_point_name, max_components)
                        .map_err(|error| CompilerError::General {
                            message: error.to_string(),
                        })?;
                let component_refs: Vec<&str> = components.iter().map(String::as_str).collect();
                let canonical_path = format_string_path(&component_refs).map_err(|error| {
                    CompilerError::General {
                        message: error.to_string(),
                    }
                })?;
                if policy.inner.rule_paths.contains(&canonical_path) {
                    canonical_path
                } else {
                    entry_point_name.to_string()
                }
            };
            let rule_idx = compiler.get_or_assign_rule_index(&rule_path)?;
            compiler
                .entry_points
                .insert(entry_point_name.to_string(), instruction_index);
            compiler.emit_call_rule(result_reg, rule_idx);

            compiler.emit_return(result_reg);
        }

        compiler.compile_worklist_rules(rules)?;

        let program = Arc::new(compiler.finish()?);
        Ok(program)
    }

    fn compile_worklist_rules(
        &mut self,
        rules: &Map<String, Vec<crate::ast::NodeRef<Rule>>>,
    ) -> Result<()> {
        let mut compiled_rules = BTreeSet::new();
        let mut call_stack = Vec::new();

        while !self.rule_worklist.is_empty() {
            let entry = self.rule_worklist.remove(0);

            if let Some(&target_rule_index) = self.rule_index_map.get(&entry.rule_path) {
                if entry.call_stack.contains(&target_rule_index) {
                    let mut chain = Vec::new();
                    let mut found_start = false;
                    for &rule_idx in &entry.call_stack {
                        if rule_idx == target_rule_index {
                            found_start = true;
                        }
                        if found_start {
                            if let Some((rule_path, _)) =
                                self.rule_index_map.iter().find(|(_, &idx)| idx == rule_idx)
                            {
                                chain.push(rule_path.clone());
                            }
                        }
                    }
                    chain.push(entry.rule_path.clone());

                    return Err(CompilerError::General {
                        message: format!(
                            "Compile-time recursion detected in rule call chain: {}",
                            chain.join(" -> ")
                        ),
                    }
                    .into());
                }
            }

            if compiled_rules.contains(&entry.rule_path) {
                continue;
            }

            let rule_index = if let Some(&index) = self.rule_index_map.get(&entry.rule_path) {
                index
            } else {
                return Err(CompilerError::General {
                    message: format!("Rule index not found for '{}'", entry.rule_path),
                }
                .into());
            };

            call_stack.push(entry.rule_path.clone());

            let old_rule_path = self.current_rule_path.clone();
            let old_call_stack = self.current_call_stack.clone();
            self.current_rule_path = entry.rule_path.clone();
            self.current_call_stack = entry.call_stack.clone();
            self.current_call_stack.push(rule_index);

            let result = self.compile_worklist_rule(&entry.rule_path, rules);

            self.current_rule_path = old_rule_path;
            self.current_call_stack = old_call_stack;

            call_stack.pop();

            result?;
            compiled_rules.insert(entry.rule_path);
        }
        self.validate_rule_dependencies()
    }

    fn compile_worklist_rule(
        &mut self,
        rule_path: &str,
        rules: &Map<String, Vec<crate::ast::NodeRef<Rule>>>,
    ) -> Result<()> {
        let (module_package, module_index) =
            self.find_module_package_and_index_for_rule(rule_path, rules)?;

        let saved_package = self.current_package.clone();
        let saved_module_index = self.current_module_index;
        self.current_package = module_package.clone();
        self.current_module_index = module_index;

        let saved_register_counter = self.register_counter;
        if let Some(rule_definitions) = rules.get(rule_path) {
            let Some(rule_index) = self.rule_index_map.get(rule_path).copied() else {
                return Err(CompilerError::General {
                    message: format!(
                        "Rule '{}' not found in rule index map during compilation",
                        rule_path
                    ),
                }
                .into());
            };
            let rule_type = self.rule_types[rule_index as usize].clone();

            let result_register = 0;

            while self.rule_result_registers.len() <= rule_index as usize {
                self.rule_result_registers.push(0);
            }
            self.rule_result_registers[rule_index as usize] = result_register;

            while self.rule_definitions.len() <= rule_index as usize {
                self.rule_definitions.push(Vec::new());
            }

            while self.rule_definition_function_params.len() <= rule_index as usize {
                self.rule_definition_function_params.push(Vec::new());
            }

            while self.rule_definition_destructuring_patterns.len() <= rule_index as usize {
                self.rule_definition_destructuring_patterns.push(Vec::new());
            }

            while self.rule_definition_else_bodies.len() <= rule_index as usize {
                self.rule_definition_else_bodies.push(Vec::new());
            }

            while self.rule_definition_static_values.len() <= rule_index as usize {
                self.rule_definition_static_values.push(Vec::new());
            }

            let mut num_registers_used = 0;
            let mut rule_param_count: Option<usize> = None;

            for (def_idx, rule_ref) in rule_definitions.iter().enumerate() {
                ::core::convert::identity(def_idx);
                if let Rule::Spec { head, bodies, span } = rule_ref.as_ref() {
                    self.push_scope();
                    self.register_counter = 0;

                    let result_register = self.alloc_register()?;

                    self.current_module_index = self.find_module_index_for_rule(rule_ref)?;

                    let (key_expr, value_expr) = match head {
                        RuleHead::Compr { refr, assign, .. } => {
                            if rule_type == RuleType::PartialObject {
                                self.validate_partial_object_shape(refr)?;
                            }

                            self.rule_definition_function_params[rule_index as usize].push(None);
                            self.rule_definition_destructuring_patterns[rule_index as usize]
                                .push(None);

                            let output_expr = assign.as_ref().map(|assign| assign.value.clone());
                            let key_expr = match refr.as_ref() {
                                Expr::RefBrack { index, .. } => Some(index.clone()),
                                _ => None,
                            };
                            (key_expr, output_expr)
                        }
                        RuleHead::Set { key, .. } => {
                            self.rule_definition_function_params[rule_index as usize].push(None);
                            self.rule_definition_destructuring_patterns[rule_index as usize]
                                .push(None);

                            (None, key.clone())
                        }
                        RuleHead::Func { assign, args, .. } => {
                            let mut param_names = Vec::new();
                            let mut last_param_span: Option<Span> = None;

                            let destructuring_entry = if args.is_empty() {
                                None
                            } else {
                                Some(self.program.instructions.len())
                            };

                            let param_base_register = self.register_counter;
                            self.register_counter =
                                self.register_counter.saturating_add(args.len() as u8);

                            for (arg_idx, arg) in args.iter().enumerate() {
                                let param_reg = param_base_register + arg_idx as u8;

                                let param_name = match arg.as_ref() {
                                    Expr::Var {
                                        value: Value::String(name),
                                        ..
                                    } => name.to_string(),
                                    _ => format!("__param_{}", arg_idx),
                                };
                                param_names.push(param_name);

                                let context_desc = format!("function parameter {arg_idx}");
                                let binding_plan =
                                    self.expect_binding_plan_for_expr(arg, &context_desc)?;

                                if let BindingPlan::Parameter { .. } = &binding_plan {
                                    let _ = self
                                        .apply_binding_plan(&binding_plan, param_reg, arg.span())
                                        .map_err(|e| CompilerError::from(e).at(arg.span()))?;
                                } else {
                                    return Err(CompilerError::UnexpectedBindingPlan {
                                        context: context_desc,
                                        found: format!("{binding_plan:?}"),
                                    }
                                    .at(arg.span()));
                                }

                                last_param_span = Some(arg.span().clone());
                            }

                            self.rule_definition_function_params[rule_index as usize]
                                .push(Some(param_names.clone()));

                            if let Some(entry) = destructuring_entry {
                                let success_span = last_param_span.as_ref().unwrap_or(span);
                                self.emit_instruction(
                                    crate::rvm::instructions::Instruction::DestructuringSuccess {},
                                    success_span,
                                );
                                self.rule_definition_destructuring_patterns[rule_index as usize]
                                    .push(Some(entry as u32));
                            } else {
                                self.rule_definition_destructuring_patterns[rule_index as usize]
                                    .push(None);
                            }

                            match rule_param_count {
                                None => {
                                    rule_param_count = Some(param_names.len());
                                }
                                Some(expected_count) => {
                                    if param_names.len() != expected_count {
                                        return Err(CompilerError::General {
                                            message: format!(
												"Function rule '{}' definition {} has {} parameters but expected {} parameters",
												rule_path, def_idx, param_names.len(), expected_count
											),
                                        }
                                        .at(span));
                                    }
                                }
                            }

                            match assign {
                                Some(assignment) => (None, Some(assignment.value.clone())),
                                None => (None, None),
                            }
                        }
                    };

                    let span = match (&key_expr, &value_expr) {
                        (_, Some(expr)) => expr.span().clone(),
                        (Some(expr), _) => expr.span().clone(),
                        _ => span.clone(),
                    };

                    let context = CompilationContext {
                        dest_register: result_register,
                        context_type: ContextType::Rule(rule_type.clone()),
                        key_expr,
                        value_expr,
                        span,
                        key_value_loops_hoisted: false,
                    };
                    self.push_context(context);
                    let mut body_entry_points = Vec::new();
                    let mut body_is_else = Vec::new();

                    if bodies.is_empty() {
                        let value_expr_opt = self.context_stack.last().unwrap().value_expr.clone();
                        if let Some(value_expr) = value_expr_opt {
                            let body_entry_point = self.program.instructions.len() as u32;
                            body_entry_points.push(body_entry_point);

                            self.push_scope();
                            self.reset_rule_definition_registers();

                            self.emit_instruction(
                                Instruction::RuleInit {
                                    result_reg: result_register,
                                    rule_index,
                                },
                                value_expr.span(),
                            );

                            self.emit_context_yield()?;

                            self.emit_instruction(Instruction::RuleReturn {}, value_expr.span());
                            self.pop_scope();
                        } else if let RuleHead::Func { .. } = head {
                            let span = self.context_stack.last().unwrap().span.clone();
                            let body_entry_point = self.program.instructions.len() as u32;
                            body_entry_points.push(body_entry_point);

                            self.push_scope();
                            self.reset_rule_definition_registers();

                            self.emit_instruction(
                                Instruction::RuleInit {
                                    result_reg: result_register,
                                    rule_index,
                                },
                                &span,
                            );
                            self.emit_instruction(
                                Instruction::LoadTrue {
                                    dest: result_register,
                                },
                                &span,
                            );
                            self.emit_instruction(Instruction::RuleReturn {}, &span);
                            self.pop_scope();
                        }
                    } else {
                        for (body_idx, body) in bodies.iter().enumerate() {
                            self.push_scope();
                            self.reset_rule_definition_registers();

                            let body_entry_point = self.program.instructions.len() as u32;
                            body_entry_points.push(body_entry_point);
                            body_is_else.push(body.is_else);

                            ::core::convert::identity(body_idx);

                            let previous_value_expr = self
                                .context_stack
                                .last()
                                .and_then(|ctx| ctx.value_expr.clone());
                            let mut body_value_expr =
                                body.assign.as_ref().map(|assign| assign.value.clone());
                            if body_value_expr.is_none()
                                && (body_idx == 0
                                    || matches!(
                                        rule_type,
                                        RuleType::PartialSet | RuleType::PartialObject
                                    ))
                            {
                                body_value_expr = previous_value_expr.clone();
                            }

                            if let Some(context) = self.context_stack.last_mut() {
                                context.value_expr = body_value_expr.clone();
                            }

                            self.emit_instruction(
                                Instruction::RuleInit {
                                    result_reg: result_register,
                                    rule_index,
                                },
                                &body.span,
                            );

                            if !body.query.stmts.is_empty() {
                                self.compile_query(&body.query)?;
                            } else if let Some(value_expr) = body_value_expr.clone() {
                                let value_reg = self.compile_rego_expr(&value_expr)?;
                                self.emit_instruction(
                                    Instruction::Move {
                                        dest: result_register,
                                        src: value_reg,
                                    },
                                    value_expr.span(),
                                );
                            }

                            self.emit_instruction(Instruction::RuleReturn {}, &body.span);

                            if let Some(context) = self.context_stack.last_mut() {
                                context.value_expr = previous_value_expr;
                            }

                            self.pop_scope();
                        }
                    }

                    self.pop_scope();

                    // Compute this definition's static value for early-exit analysis.
                    // A definition has a known static value if every body (including
                    // else-branches) would produce the same literal.
                    let def_static_value = if bodies.is_empty() {
                        let head_value = self
                            .context_stack
                            .last()
                            .and_then(|ctx| ctx.value_expr.clone());
                        Self::static_value_of_expr(&head_value)
                    } else {
                        let head_value = self
                            .context_stack
                            .last()
                            .and_then(|ctx| ctx.value_expr.clone());
                        let mut consistent: Option<Value> = None;
                        let mut all_same = true;
                        for (bi, b) in bodies.iter().enumerate() {
                            let mut bve: Option<ExprRef> =
                                b.assign.as_ref().map(|a| a.value.clone());
                            if bve.is_none()
                                && (bi == 0
                                    || matches!(
                                        rule_type,
                                        RuleType::PartialSet | RuleType::PartialObject
                                    ))
                            {
                                bve = head_value.clone();
                            }
                            match Self::static_value_of_expr(&bve) {
                                Some(v) => match &consistent {
                                    None => consistent = Some(v),
                                    Some(prev) => {
                                        if *prev != v {
                                            all_same = false;
                                            break;
                                        }
                                    }
                                },
                                None => {
                                    all_same = false;
                                    break;
                                }
                            }
                        }
                        if all_same {
                            consistent
                        } else {
                            None
                        }
                    };
                    self.rule_definition_static_values[rule_index as usize].push(def_static_value);

                    self.rule_definitions[rule_index as usize].push(body_entry_points);
                    self.rule_definition_else_bodies[rule_index as usize].push(body_is_else);

                    if self.register_counter > num_registers_used {
                        num_registers_used = self.register_counter;
                    }
                }
            }

            while self.rule_num_registers.len() <= rule_index as usize {
                self.rule_num_registers.push(0);
            }
            self.rule_num_registers[rule_index as usize] = num_registers_used;

            self.rule_function_param_count[rule_index as usize] = rule_param_count;

            if rule_param_count.is_none() {
                let components = self
                    .policy
                    .inner
                    .rule_path_components
                    .get(rule_path)
                    .ok_or_else(|| CompilerError::General {
                        message: format!(
                            "missing components for registered rule path '{rule_path}'"
                        ),
                    })?;
                let (rule_name, package_parts) =
                    components
                        .split_last()
                        .ok_or_else(|| CompilerError::General {
                            message: format!("invalid registered rule path '{rule_path}'"),
                        })?;
                let package_path = package_parts.to_vec();
                self.program
                    .add_rule_to_tree(&package_path, rule_name, rule_index as usize)
                    .map_err(CompilerError::from)?;
            }

            self.register_counter = saved_register_counter;
            self.current_package = saved_package;
            self.current_module_index = saved_module_index;
        } else {
            // Default-only rule — no body definitions to compile.
            // Ensure rule_num_registers is sized so finish() won't panic.
            if let Some(&rule_index) = self.rule_index_map.get(rule_path) {
                while self.rule_num_registers.len() <= rule_index as usize {
                    self.rule_num_registers.push(0);
                }

                // Default-only functions are callable, but are not data
                // documents and must not be exposed by virtual namespace
                // traversal.
                let is_default_function = self
                    .policy
                    .inner
                    .default_rules
                    .get(rule_path)
                    .is_some_and(|defaults| {
                        defaults.iter().any(|(rule_ref, _)| {
                            matches!(
                                rule_ref.as_ref(),
                                Rule::Default { args, .. } if !args.is_empty()
                            )
                        })
                    });
                let components = self
                    .policy
                    .inner
                    .rule_path_components
                    .get(rule_path)
                    .ok_or_else(|| CompilerError::General {
                        message: format!(
                            "missing components for registered rule path '{rule_path}'"
                        ),
                    })?;
                let (rule_name, package_parts) =
                    components
                        .split_last()
                        .ok_or_else(|| CompilerError::General {
                            message: format!("invalid registered rule path '{rule_path}'"),
                        })?;
                let package_path = package_parts.to_vec();
                if is_default_function {
                    self.program
                        .add_package_to_tree(&package_path)
                        .map_err(CompilerError::from)?;
                } else {
                    self.program
                        .add_rule_to_tree(&package_path, rule_name, rule_index as usize)
                        .map_err(CompilerError::from)?;
                }
            }

            self.register_counter = saved_register_counter;
            self.current_package = saved_package;
            self.current_module_index = saved_module_index;
        }

        self.compile_default_rule_for_path(rule_path)?;

        Ok(())
    }

    fn find_default_rules_for_path(
        &self,
        rule_path: &str,
    ) -> Result<Vec<(crate::ast::NodeRef<Rule>, u32, String)>> {
        let Some(default_rules) = self.policy.inner.default_rules.get(rule_path) else {
            return Ok(Vec::new());
        };

        let mut matching_defaults = Vec::new();
        for (rule_ref, _) in default_rules {
            let Rule::Default { refr, .. } = rule_ref.as_ref() else {
                continue;
            };

            for (module_index, module) in self.policy.get_modules().iter().enumerate() {
                if !module.policy.contains(rule_ref) {
                    continue;
                }

                let module_package =
                    get_path_string(&module.package.refr, Some("data")).map_err(|error| {
                        CompilerError::General {
                            message: format!(
                                "Failed to get package path for default rule: {error}"
                            ),
                        }
                    })?;
                let default_refr = match refr.as_ref() {
                    Expr::RefBrack { refr, .. } => refr,
                    _ => refr,
                };
                let default_path =
                    get_path_string(default_refr, Some(&module_package)).map_err(|error| {
                        CompilerError::General {
                            message: format!("Failed to get path for default rule: {error}"),
                        }
                    })?;
                if default_path == rule_path {
                    let module_index =
                        u32::try_from(module_index).map_err(|_| CompilerError::General {
                            message: "default rule module index exceeds u32".to_string(),
                        })?;
                    matching_defaults.push((rule_ref.clone(), module_index, module_package));
                    break;
                }
            }
        }

        Ok(matching_defaults)
    }

    fn compile_default_rule_for_path(&mut self, rule_path: &str) -> Result<()> {
        let default_rules = self.find_default_rules_for_path(rule_path)?;
        let Some((rule_ref, module_index, module_package)) = default_rules.first().cloned() else {
            return Ok(());
        };

        let has_indexed_default = default_rules.iter().any(|(rule_ref, _, _)| {
            matches!(
                rule_ref.as_ref(),
                Rule::Default { refr, .. } if matches!(refr.as_ref(), Expr::RefBrack { .. })
            )
        });
        if has_indexed_default {
            let all_indexed = default_rules.iter().all(|(rule_ref, _, _)| {
                matches!(
                    rule_ref.as_ref(),
                    Rule::Default { refr, .. } if matches!(refr.as_ref(), Expr::RefBrack { .. })
                )
            });
            if !all_indexed {
                return Err(CompilerError::General {
                    message: format!(
                        "indexed and complete defaults cannot be combined for '{rule_path}'"
                    ),
                }
                .into());
            }
            return self.compile_indexed_defaults_for_path(rule_path, &default_rules);
        }

        let Rule::Default {
            args, value, span, ..
        } = rule_ref.as_ref()
        else {
            return Ok(());
        };

        let rule_index =
            *self
                .rule_index_map
                .get(rule_path)
                .ok_or_else(|| CompilerError::General {
                    message: format!("Rule index not found for default rule '{rule_path}'"),
                })?;
        let rule_index_usize = usize::from(rule_index);

        if !args.is_empty() {
            let expected_count = args.len();
            match self
                .rule_function_param_count
                .get(rule_index_usize)
                .copied()
                .flatten()
            {
                Some(actual_count) if actual_count != expected_count => {
                    return Err(CompilerError::General {
                        message: format!(
                            "default function '{rule_path}' has {} parameters but expected {}",
                            expected_count, actual_count
                        ),
                    }
                    .at(span));
                }
                None => {
                    if let Some(param_count) =
                        self.rule_function_param_count.get_mut(rule_index_usize)
                    {
                        *param_count = Some(expected_count);
                    }
                }
                _ => {}
            }
        }

        if let Some(value) = super::expressions::try_eval_const(value.as_ref()) {
            let literal_index = self.add_literal(value);
            self.default_literal_indices
                .insert(rule_path.to_string(), literal_index);
            return Ok(());
        }

        let saved_package = self.current_package.clone();
        let saved_module_index = self.current_module_index;
        let saved_register_counter = self.register_counter;
        let saved_input_register = self.current_input_register;
        let saved_data_register = self.current_data_register;
        let saved_loop_expr_register_map = core::mem::take(&mut self.loop_expr_register_map);

        self.current_package = module_package;
        self.current_module_index = module_index;
        self.register_counter = 0;
        self.current_input_register = None;
        self.current_data_register = None;
        self.push_scope();
        self.reset_rule_definition_registers();

        let result_register = self.alloc_register()?;
        for arg in args {
            let parameter_register = self.alloc_register()?;
            if let Expr::Var {
                value: Value::String(name),
                ..
            } = arg.as_ref()
            {
                self.add_variable(name, parameter_register);
            } else {
                return Err(CompilerError::General {
                    message: "default function parameters must be variables".to_string(),
                }
                .at(arg.span()));
            }
        }
        let entry_point =
            u32::try_from(self.program.instructions.len()).map_err(|_| CompilerError::General {
                message: format!("default entry point for '{rule_path}' exceeds u32"),
            })?;
        let value_register = self.compile_rego_expr(value)?;
        self.emit_instruction(
            Instruction::Move {
                dest: result_register,
                src: value_register,
            },
            value.span(),
        );
        self.emit_instruction(Instruction::RuleReturn {}, span);

        self.default_entry_points
            .insert(rule_path.to_string(), entry_point);
        if let Some(num_registers) = self.rule_num_registers.get_mut(rule_index_usize) {
            *num_registers = (*num_registers).max(self.register_counter);
        }

        self.pop_scope();
        self.current_package = saved_package;
        self.current_module_index = saved_module_index;
        self.register_counter = saved_register_counter;
        self.current_input_register = saved_input_register;
        self.current_data_register = saved_data_register;
        self.loop_expr_register_map = saved_loop_expr_register_map;

        Ok(())
    }

    fn compile_indexed_defaults_for_path(
        &mut self,
        rule_path: &str,
        defaults: &[(crate::ast::NodeRef<Rule>, u32, String)],
    ) -> Result<()> {
        let rule_index =
            *self
                .rule_index_map
                .get(rule_path)
                .ok_or_else(|| CompilerError::General {
                    message: format!("Rule index not found for default rule '{rule_path}'"),
                })?;
        let rule_index_usize = usize::from(rule_index);

        let mut static_object = Value::new_object();
        let mut all_static = true;
        for (rule_ref, _, _) in defaults {
            let Rule::Default {
                refr,
                args,
                value,
                span,
                ..
            } = rule_ref.as_ref()
            else {
                continue;
            };
            if !args.is_empty() {
                return Err(CompilerError::General {
                    message: format!("indexed default '{rule_path}' cannot be a function"),
                }
                .at(span));
            }
            let Expr::RefBrack { index, .. } = refr.as_ref() else {
                return Err(CompilerError::General {
                    message: format!("indexed default '{rule_path}' has no index expression"),
                }
                .at(span));
            };
            match (
                super::expressions::try_eval_const(index.as_ref()),
                super::expressions::try_eval_const(value.as_ref()),
            ) {
                (Some(key), Some(value)) => {
                    let fields =
                        static_object
                            .as_object_mut()
                            .map_err(|error| CompilerError::General {
                                message: error.to_string(),
                            })?;
                    fields.insert(key, value);
                }
                _ => all_static = false,
            }
        }

        if all_static {
            let literal_index = self.add_literal(static_object);
            self.default_literal_indices
                .insert(rule_path.to_string(), literal_index);
            return Ok(());
        }

        let saved_package = self.current_package.clone();
        let saved_module_index = self.current_module_index;
        let saved_register_counter = self.register_counter;
        let saved_input_register = self.current_input_register;
        let saved_data_register = self.current_data_register;
        let saved_loop_expr_register_map = core::mem::take(&mut self.loop_expr_register_map);

        self.register_counter = 0;
        self.current_input_register = None;
        self.current_data_register = None;
        self.push_scope();
        self.reset_rule_definition_registers();

        let result_register = self.alloc_register()?;
        let empty_object_index = self.add_literal(Value::new_object());
        let entry_point =
            u32::try_from(self.program.instructions.len()).map_err(|_| CompilerError::General {
                message: format!("default entry point for '{rule_path}' exceeds u32"),
            })?;
        self.emit_instruction(
            Instruction::Load {
                dest: result_register,
                literal_idx: empty_object_index,
            },
            defaults
                .first()
                .and_then(|(rule_ref, _, _)| match rule_ref.as_ref() {
                    Rule::Default { span, .. } => Some(span),
                    _ => None,
                })
                .ok_or_else(|| CompilerError::General {
                    message: format!("indexed default '{rule_path}' has no source span"),
                })?,
        );

        let mut max_register_count = self.register_counter;
        let mut return_span = None;
        for (rule_ref, module_index, module_package) in defaults {
            let Rule::Default {
                refr,
                args,
                value,
                span,
                ..
            } = rule_ref.as_ref()
            else {
                continue;
            };
            if !args.is_empty() {
                return Err(CompilerError::General {
                    message: format!("indexed default '{rule_path}' cannot be a function"),
                }
                .at(span));
            }
            let Expr::RefBrack { index, .. } = refr.as_ref() else {
                return Err(CompilerError::General {
                    message: format!("indexed default '{rule_path}' has no index expression"),
                }
                .at(span));
            };

            self.current_package = module_package.clone();
            self.current_module_index = *module_index;
            self.register_counter = 1;
            self.push_scope();
            self.reset_rule_definition_registers();
            let key_register = self.compile_rego_expr(index)?;
            let value_register = self.compile_rego_expr(value)?;
            self.emit_instruction(
                Instruction::ObjectSet {
                    obj: result_register,
                    key: key_register,
                    value: value_register,
                },
                span,
            );
            max_register_count = max_register_count.max(self.register_counter);
            return_span = Some(span);
            self.pop_scope();
        }

        let span = return_span.ok_or_else(|| CompilerError::General {
            message: format!("indexed default '{rule_path}' has no source span"),
        })?;
        self.emit_instruction(Instruction::RuleReturn {}, span);

        self.pop_scope();
        self.current_package = saved_package;
        self.current_module_index = saved_module_index;
        self.register_counter = saved_register_counter;
        self.current_input_register = saved_input_register;
        self.current_data_register = saved_data_register;
        self.loop_expr_register_map = saved_loop_expr_register_map;

        self.default_entry_points
            .insert(rule_path.to_string(), entry_point);
        if let Some(num_registers) = self.rule_num_registers.get_mut(rule_index_usize) {
            *num_registers = (*num_registers).max(max_register_count);
        }

        Ok(())
    }
}

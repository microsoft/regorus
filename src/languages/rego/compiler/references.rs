// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![allow(
    clippy::indexing_slicing,
    clippy::expect_used,
    clippy::as_conversions,
    clippy::unused_trait_names,
    clippy::pattern_type_mismatch
)]

use super::{Compiler, CompilerError, Register, Result, WorklistEntry};
use crate::lexer::Span;
use crate::rvm::instructions::{
    ChainedIndexParams, LiteralOrRegister, VirtualDataDocumentLookupParams,
};
use crate::rvm::Instruction;
use crate::utils::{
    append_path_component, append_path_value_component, format_path_components, PathComponent,
};
use crate::Value;
use alloc::collections::BTreeSet;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ast::{Expr, ExprRef};

/// Component of a reference chain - either a literal field or a dynamic expression
#[derive(Debug, Clone)]
pub(super) enum AccessComponent {
    /// Static field access (e.g., .field_name)
    Field(String),
    /// Dynamic access (e.g., [expr])
    Expression(ExprRef),
}

/// Root of a reference chain - either a named variable or another arbitrary expression
#[derive(Debug, Clone)]
pub(super) enum ReferenceRoot {
    Variable(String),
    Expression(ExprRef),
}

/// Represents a chained reference like data.a.b[expr].c[expr]
#[derive(Debug, Clone)]
pub(super) struct ReferenceChain {
    /// The root of the chain (variable or arbitrary expression)
    pub(super) root: ReferenceRoot,
    /// Chain of field accesses - either literal field names or dynamic expressions
    pub(super) components: Vec<AccessComponent>,
}

impl ReferenceChain {
    fn static_component(component: &AccessComponent) -> Option<PathComponent> {
        match component {
            AccessComponent::Field(field) => Some(PathComponent::String(field.clone())),
            AccessComponent::Expression(expr) => match expr.as_ref() {
                Expr::String { value, .. } => value
                    .as_string()
                    .ok()
                    .map(|s| PathComponent::String(s.as_ref().to_string())),
                Expr::Number { value, .. } => value
                    .as_number()
                    .ok()
                    .map(|n| PathComponent::Number(n.clone())),
                Expr::Bool { value, .. } => value.as_bool().ok().map(|b| PathComponent::Bool(*b)),
                Expr::Null { .. } => Some(PathComponent::Null),
                _ => None,
            },
        }
    }

    /// Get the static prefix path (all literal scalar components from the start)
    pub(super) fn get_static_prefix(&self) -> Option<Vec<PathComponent>> {
        let ReferenceRoot::Variable(root) = &self.root else {
            return None;
        };

        let mut prefix = vec![PathComponent::String(root.clone())];
        for component in &self.components {
            if let Some(static_part) = Self::static_component(component) {
                prefix.push(static_part);
            } else {
                break;
            }
        }
        Some(prefix)
    }
}

/// Parse a chained reference expression into a ReferenceChain
pub(super) fn parse_reference_chain(expr: &ExprRef) -> Result<ReferenceChain> {
    let mut components = Vec::new();
    let mut current_expr = expr;

    // Walk the chain backwards to collect components
    loop {
        match current_expr.as_ref() {
            Expr::Var { span, .. } => {
                // Found the root variable
                let root = ReferenceRoot::Variable(span.text().to_string());
                components.reverse(); // We built backwards, so reverse
                return Ok(ReferenceChain { root, components });
            }
            Expr::RefDot { refr, field, .. } => {
                let (span, _) = field;
                components.push(AccessComponent::Field(span.text().to_string()));
                current_expr = refr;
            }
            Expr::RefBrack { refr, index, .. } => {
                // Bracket access - check if it's a string literal or dynamic
                match index.as_ref() {
                    Expr::String { value, .. } => {
                        // String literal - treat as static field
                        components.push(AccessComponent::Field(
                            value
                                .as_string()
                                .map_err(CompilerError::from)?
                                .as_ref()
                                .to_string(),
                        ));
                    }
                    _ => {
                        // Dynamic expression
                        components.push(AccessComponent::Expression(index.clone()));
                    }
                }
                current_expr = refr;
            }
            _ => {
                // Fallback root expression (e.g., array literal, function call)
                components.reverse();
                return Ok(ReferenceChain {
                    root: ReferenceRoot::Expression(current_expr.clone()),
                    components,
                });
            }
        }
    }
}

impl<'a> Compiler<'a> {
    /// Compile chained reference expressions (Var, RefDot, RefBrack chains)
    /// Uses ReferenceChain to analyze and optimize the access pattern
    pub(super) fn compile_chained_ref(&mut self, expr: &ExprRef, span: &Span) -> Result<Register> {
        // Parse the expression into a reference chain
        let chain = parse_reference_chain(expr)?;

        match chain.root.clone() {
            ReferenceRoot::Variable(name) => match name.as_str() {
                "input" => self.compile_input_chain(&chain, span),
                "data" => self.compile_data_chain(&chain, span),
                _ => self.compile_local_var_chain(&name, &chain, span),
            },
            ReferenceRoot::Expression(root_expr) => {
                let root_reg =
                    self.compile_rego_expr_with_span(&root_expr, root_expr.span(), false)?;
                self.compile_chain_access(root_reg, &chain.components, span)
            }
        }
    }

    /// Compile input variable access chain
    fn compile_input_chain(&mut self, chain: &ReferenceChain, span: &Span) -> Result<Register> {
        let input_reg = self.resolve_variable("input", span)?;

        if chain.components.is_empty() {
            // Just "input"
            return Ok(input_reg);
        }

        self.compile_chain_access(input_reg, &chain.components, span)
    }

    /// Compile data namespace access chain (may involve rules)
    fn compile_data_chain(&mut self, chain: &ReferenceChain, span: &Span) -> Result<Register> {
        if chain.components.is_empty() {
            // Just "data" - direct access to data root is not allowed
            return Err(CompilerError::DirectDataAccess.at(span));
        }

        // Build the static prefix path components for rule matching
        let static_prefix = chain
            .get_static_prefix()
            .expect("data references must have variable roots");

        // Try to find the longest matching rule prefix
        // Start from the full path and work backwards
        for i in (1..static_prefix.len()).rev() {
            // Start from 1 to skip just "data"
            let rule_candidate =
                format_path_components(&static_prefix[0..=i]).map_err(CompilerError::from)?;

            if self.policy.inner.rule_paths.contains(&rule_candidate) {
                if let Ok(rule_index) = self.get_or_assign_rule_index(&rule_candidate) {
                    // Found a rule match! Call the rule
                    let rule_result_reg = self.alloc_register()?;
                    self.emit_instruction(
                        Instruction::CallRule {
                            dest: rule_result_reg,
                            rule_index,
                        },
                        span,
                    );

                    // Handle remaining components after the matched rule
                    let consumed_components = i;
                    if consumed_components < chain.components.len() {
                        let remaining_components = &chain.components[consumed_components..];
                        return self.compile_chain_access(
                            rule_result_reg,
                            remaining_components,
                            span,
                        );
                    }

                    return Ok(rule_result_reg);
                }
            }
        }

        // Check if this path could be a prefix of any rules or packages (for virtual document lookup)
        // Convert the full chain to a pattern that includes wildcards for dynamic components
        let path_pattern = self.create_path_pattern(&chain.components);
        let matching_rules: BTreeSet<String> = self
            .policy
            .inner
            .rule_paths
            .iter()
            .filter(|rule_path| self.matches_path_pattern(rule_path, &path_pattern))
            .cloned()
            .collect();

        // Packages under the read path are part of its value even without rules.
        let mut matches_package = false;
        for package_path in &self.package_paths {
            if path_pattern.len() <= package_path.len()
                && path_pattern
                    .iter()
                    .zip(package_path)
                    .all(|(p, n)| p.as_ref().is_none_or(|p| p.as_str() == Some(n.as_str())))
            {
                matches_package = true;
                let package_path: Vec<&str> = package_path.iter().map(String::as_str).collect();
                // Errors are ignored: a rule already defined on this path keeps
                // its leaf (OPA rejects such policies).
                if let Ok(node @ &mut Value::Undefined) =
                    self.program.rule_tree.make_or_get_value_mut(&package_path)
                {
                    *node = Value::new_object();
                }
            }
        }

        if !matching_rules.is_empty() || matches_package {
            // This path is a prefix of some rules or packages - use DataVirtualDocumentLookup
            for rule_path in &matching_rules {
                if !self
                    .rule_worklist
                    .iter()
                    .any(|entry| entry.rule_path == *rule_path)
                {
                    // Assign a rule index for this rule before adding to worklist
                    self.get_or_assign_rule_index(rule_path)?;
                    let entry =
                        WorklistEntry::new(rule_path.clone(), self.current_call_stack.clone());
                    self.rule_worklist.push(entry);
                }
            }

            return self.compile_data_virtual_lookup(&chain.components, span);
        }

        // No rules involved - simple data access
        let data_reg = self.resolve_variable("data", span)?;
        self.compile_chain_access(data_reg, &chain.components, span)
    }

    /// Create a path pattern from access components, using `None` for dynamic components
    /// e.g., [Field("a"), Expression(var), Field("b")] becomes [Some("data"), Some("a"), None, Some("b")]
    fn create_path_pattern(&self, components: &[AccessComponent]) -> Vec<Option<PathComponent>> {
        let mut pattern_parts = vec![Some(PathComponent::String("data".to_string()))];

        for component in components {
            pattern_parts.push(ReferenceChain::static_component(component));
        }

        pattern_parts
    }

    /// Check if a rule path matches the given pattern with wildcards
    /// e.g., "data.test.users.alice_profile" matches "data.test.users.*"
    fn matches_path_pattern(&self, rule_path: &str, pattern: &[Option<PathComponent>]) -> bool {
        let Some(rule_parts) = self.policy.inner.rule_path_components.get(rule_path) else {
            return false;
        };
        // Check how many components of the pattern the rule can match
        let match_length = rule_parts.len().min(pattern.len());

        // Check if the rule matches the pattern up to the available components
        for i in 0..match_length {
            let rule_part = &rule_parts[i];
            let pattern_part = &pattern[i];
            if pattern_part.is_some() && pattern_part.as_ref() != Some(rule_part) {
                return false;
            }
        }

        // Rule matches if all overlapping components match:
        // 1. When rule_parts.len() >= pattern.len(), the pattern is a prefix of (or equals) the rule.
        // 2. When rule_parts.len() < pattern.len(), the remaining pattern selectors index into the rule's result.
        match_length > 0
    }

    /// Compile local variable access chain
    fn compile_local_var_chain(
        &mut self,
        root: &str,
        chain: &ReferenceChain,
        span: &Span,
    ) -> Result<Register> {
        // Check if it's a local variable first (precedence over rules)
        if let Some(var_reg) = self.lookup_variable(root) {
            if chain.components.is_empty() {
                return Ok(var_reg);
            }
            return self.compile_chain_access(var_reg, &chain.components, span);
        }

        // Check if there's a rule in the current package that matches
        let current_pkg_prefix =
            append_path_component(&self.current_package, root).map_err(CompilerError::from)?;

        // Build static path for rule matching
        let mut static_components = Vec::new();
        for component in &chain.components {
            if let Some(static_part) = ReferenceChain::static_component(component) {
                static_components.push(static_part);
            } else {
                break; // Stop at first dynamic component
            }
        }

        // Try to find the longest matching rule prefix
        for i in (0..=static_components.len()).rev() {
            let mut rule_candidate = current_pkg_prefix.clone();
            for component in static_components.iter().take(i) {
                rule_candidate =
                    append_path_value_component(&rule_candidate, &component.to_value())
                        .map_err(CompilerError::from)?;
            }

            if self.policy.inner.rule_paths.contains(&rule_candidate) {
                if let Ok(rule_index) = self.get_or_assign_rule_index(&rule_candidate) {
                    let rule_result_reg = self.alloc_register()?;
                    self.emit_instruction(
                        Instruction::CallRule {
                            dest: rule_result_reg,
                            rule_index,
                        },
                        span,
                    );

                    // Handle remaining components after the matched rule
                    let consumed_components = i; // Number of components consumed by the rule (excluding root)
                    if consumed_components < chain.components.len() {
                        let remaining_components = &chain.components[consumed_components..];
                        return self.compile_chain_access(
                            rule_result_reg,
                            remaining_components,
                            span,
                        );
                    }

                    return Ok(rule_result_reg);
                }
            }
        }

        // Check if `root` + `chain.components` in the current package is a prefix of any
        // ref-head rules (e.g., `items[k].blocked` where `items[1].blocked := true`).
        if let Some(module) = self
            .policy
            .inner
            .modules
            .get(self.current_module_index as usize)
        {
            if let Ok(pkg_parts) = crate::utils::get_rule_path_components(&module.package.refr) {
                let mut full_components = Vec::with_capacity(
                    pkg_parts
                        .len()
                        .saturating_add(1)
                        .saturating_add(chain.components.len()),
                );
                for part in &pkg_parts {
                    if let Some(s) = part.as_str() {
                        full_components.push(AccessComponent::Field(s.to_string()));
                    }
                }
                full_components.push(AccessComponent::Field(root.to_string()));
                full_components.extend(chain.components.iter().cloned());

                let path_pattern = self.create_path_pattern(&full_components);
                let matching_rules: BTreeSet<String> = self
                    .policy
                    .inner
                    .rule_paths
                    .iter()
                    .filter(|rule_path| self.matches_path_pattern(rule_path, &path_pattern))
                    .cloned()
                    .collect();

                if !matching_rules.is_empty() {
                    for rule_path in &matching_rules {
                        if !self
                            .rule_worklist
                            .iter()
                            .any(|entry| entry.rule_path == *rule_path)
                        {
                            self.get_or_assign_rule_index(rule_path)?;
                            let entry = WorklistEntry::new(
                                rule_path.clone(),
                                self.current_call_stack.clone(),
                            );
                            self.rule_worklist.push(entry);
                        }
                    }
                    return self.compile_data_virtual_lookup(&full_components, span);
                }

                // If `root` is a registered namespace prefix in the current package
                // (e.g., `items[1].v := 7` exists and the query accesses `items[2].v`),
                // route through qualified virtual/base data lookup so absent members
                // evaluate to Undefined rather than an UndefinedVariable compile error.
                let root_path = append_path_component(&self.current_package, root)
                    .map_err(CompilerError::from)?;
                if self.policy.inner.rules.contains_key(&root_path)
                    || self.policy.inner.default_rules.contains_key(&root_path)
                {
                    return self.compile_data_virtual_lookup(&full_components, span);
                }
            }
        }

        // No rule found; fall back to module-level imports.
        let import_key =
            append_path_component(&self.current_package, root).map_err(CompilerError::from)?;
        if let Some(import_expr) = self.policy.inner.imports.get(&import_key) {
            let import_reg =
                self.compile_rego_expr_with_span(import_expr, import_expr.span(), false)?;
            if chain.components.is_empty() {
                return Ok(import_reg);
            }
            return self.compile_chain_access(import_reg, &chain.components, span);
        }

        // No rule or import found - undefined variable
        Err(CompilerError::UndefinedVariable {
            name: root.to_string(),
        }
        .at(span))
    }

    /// Compile chain access using appropriate instructions based on chain length and complexity
    fn compile_chain_access(
        &mut self,
        root_reg: Register,
        components: &[AccessComponent],
        span: &Span,
    ) -> Result<Register> {
        if components.is_empty() {
            return Ok(root_reg);
        }

        if components.len() == 1 {
            // Single level access - use optimized instructions
            match &components[0] {
                AccessComponent::Field(field) => {
                    let dest_reg = self.alloc_register()?;
                    let literal_idx = self.add_literal(Value::String(field.clone().into()));
                    self.emit_instruction(
                        Instruction::IndexLiteral {
                            dest: dest_reg,
                            container: root_reg,
                            literal_idx,
                        },
                        span,
                    );
                    Ok(dest_reg)
                }
                AccessComponent::Expression(expr) => {
                    let dest_reg = self.alloc_register()?;
                    let key_reg = self.compile_rego_expr_with_span(expr, expr.span(), false)?;
                    self.emit_instruction(
                        Instruction::Index {
                            dest: dest_reg,
                            container: root_reg,
                            key: key_reg,
                        },
                        span,
                    );
                    Ok(dest_reg)
                }
            }
        } else {
            // Multi-level access - use ChainedIndex
            let dest_reg = self.alloc_register()?;
            let mut path_components = Vec::new();

            for component in components {
                match component {
                    AccessComponent::Field(field) => {
                        let literal_idx = self.add_literal(Value::String(field.clone().into()));
                        path_components.push(LiteralOrRegister::Literal(literal_idx));
                    }
                    AccessComponent::Expression(expr) => {
                        let reg = self.compile_rego_expr_with_span(expr, expr.span(), false)?;
                        path_components.push(LiteralOrRegister::Register(reg));
                    }
                }
            }

            let params = ChainedIndexParams {
                dest: dest_reg,
                root: root_reg,
                path_components,
            };

            let params_index = self.program.instruction_data.chained_index_params.len() as u16;
            self.program
                .instruction_data
                .chained_index_params
                .push(params);

            self.emit_instruction(Instruction::ChainedIndex { params_index }, span);

            Ok(dest_reg)
        }
    }

    /// Compile data virtual document lookup for rule-involved data access
    fn compile_data_virtual_lookup(
        &mut self,
        components: &[AccessComponent],
        span: &Span,
    ) -> Result<Register> {
        let dest_reg = self.alloc_register()?;
        let mut path_components = Vec::new();

        for component in components {
            match component {
                AccessComponent::Field(field) => {
                    let literal_idx = self.add_literal(Value::String(field.clone().into()));
                    path_components.push(LiteralOrRegister::Literal(literal_idx));
                }
                AccessComponent::Expression(expr) => {
                    let reg = self.compile_rego_expr_with_span(expr, expr.span(), false)?;
                    path_components.push(LiteralOrRegister::Register(reg));
                }
            }
        }

        let params = VirtualDataDocumentLookupParams {
            dest: dest_reg,
            path_components,
        };

        let params_index = self
            .program
            .instruction_data
            .virtual_data_document_lookup_params
            .len() as u16;
        self.program
            .instruction_data
            .virtual_data_document_lookup_params
            .push(params);

        self.emit_instruction(
            Instruction::VirtualDataDocumentLookup { params_index },
            span,
        );

        // Set flag indicating runtime recursion check is needed
        self.program.needs_runtime_recursion_check = true;

        Ok(dest_reg)
    }
}

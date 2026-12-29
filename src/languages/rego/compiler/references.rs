// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![allow(
    clippy::indexing_slicing,
    clippy::expect_used,
    clippy::as_conversions,
    clippy::unused_trait_names,
    clippy::pattern_type_mismatch
)]

use super::rules::is_v0_dotted_set;
use super::{Compiler, CompilerError, Register, Result, WorklistEntry};
use crate::lexer::Span;
use crate::rvm::instructions::{
    ChainedIndexParams, LiteralOrRegister, VirtualDataDocumentLookupParams,
};
use crate::rvm::Instruction;
use crate::utils::{append_path_component, format_string_path};
use crate::Value;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ast::{Expr, ExprRef, Rule, RuleHead};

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
    /// Get the static prefix path (all literal components from the start)
    pub(super) fn get_static_prefix(&self) -> Option<Vec<&str>> {
        let ReferenceRoot::Variable(root) = &self.root else {
            return None;
        };

        let mut prefix = vec![root.as_str()];
        for component in &self.components {
            match component {
                AccessComponent::Field(field) => prefix.push(field.as_str()),
                AccessComponent::Expression(_) => break,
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
                    Expr::String { value, .. } | Expr::RawString { value, .. } => {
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

        if let Some(value) = self.compile_shadowed_default_read("data", &chain.components, span)? {
            return Ok(value);
        }

        // Try to find the longest matching rule prefix
        // Start from the full path and work backwards
        for i in (1..static_prefix.len()).rev() {
            // Start from 1 to skip just "data"
            let rule_candidate =
                format_string_path(&static_prefix[0..=i]).map_err(CompilerError::from)?;

            // A shadowed default's rule produces its base's value (see above).
            if self
                .policy
                .inner
                .shadowed_defaults
                .contains_key(&rule_candidate)
            {
                continue;
            }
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
                    return self.compile_chain_access(rule_result_reg, remaining_components, span);
                }

                return Ok(rule_result_reg);
            }
        }

        // Check if this path could be a prefix of any rules or packages (for virtual document lookup)
        // Convert the full chain to a pattern that includes wildcards for dynamic components
        let path_pattern = self.create_path_pattern(&chain.components);
        let matching_rules: BTreeSet<String> = self
            .policy
            .inner
            .rules
            .keys()
            .chain(self.policy.inner.default_rules.keys())
            // A prefix of a rule path, such as `data.t.a` for `a.b := 1`, is not a rule.
            .filter(|rule_path| self.policy.inner.rule_paths.contains(*rule_path))
            // Functions are not part of a package's value.
            .filter(|rule_path| !self.is_function_path(rule_path))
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
                    .all(|(p, n)| p.as_ref().is_none_or(|p| p == n))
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
                self.reject_v0_dotted_set(rule_path, span)?;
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

    fn is_function_path(&self, rule_path: &str) -> bool {
        self.policy.inner.rules.get(rule_path).is_some_and(|rules| {
            rules.iter().all(|rule| {
                matches!(
                    rule.as_ref(),
                    Rule::Spec {
                        head: RuleHead::Func { .. },
                        ..
                    }
                )
            })
        })
    }

    /// The parser records the v0 set rule `a.b { ... }` at `a.b`, so reading it through
    /// `a` would give `{"b": ...}` instead of a set that contains "b".
    fn reject_v0_dotted_set(&self, rule_path: &str, span: &Span) -> Result<()> {
        let rules = self.policy.inner.rules.get(rule_path);
        if rules.is_some_and(|rules| rules.iter().all(is_v0_dotted_set)) {
            return Err(CompilerError::General {
                message: format!(
                    "reading set rule '{rule_path}' through its package or a computed key is not supported; use `contains`"
                ),
            }
            .at(span));
        }
        Ok(())
    }

    /// Create a path pattern from access components, using '*' for dynamic components
    /// e.g., [Field("a"), Expression(...), Field("b")] becomes "data.a.*.b"
    fn create_path_pattern(&self, components: &[AccessComponent]) -> Vec<Option<String>> {
        let mut pattern_parts = vec![Some("data".to_string())];

        for component in components {
            match component {
                AccessComponent::Field(field) => pattern_parts.push(Some(field.clone())),
                AccessComponent::Expression(_) => pattern_parts.push(None),
            }
        }

        pattern_parts
    }

    /// Check if a rule path matches the given pattern with wildcards
    /// e.g., "data.test.users.alice_profile" matches "data.test.users.*"
    fn matches_path_pattern(&self, rule_path: &str, pattern: &[Option<String>]) -> bool {
        let Some(rule_parts) = self.policy.inner.rule_path_components.get(rule_path) else {
            return false;
        };
        // Check how many components of the pattern the rule can match
        let match_length = rule_parts.len().min(pattern.len());

        // Check if the rule matches the pattern up to the available components
        for i in 0..match_length {
            let rule_part = &rule_parts[i];
            let pattern_part = &pattern[i];
            if pattern_part.is_none() {
                // Wildcard in pattern matches any non-empty rule component exactly
                if rule_part.is_empty() {
                    return false;
                }
            } else if pattern_part.as_ref() != Some(rule_part) {
                return false;
            }
        }

        // A longer rule is part of the value read. A shorter one is the value
        // the rest of the pattern reads from.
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

        // A name registered only through shadowed defaults (see
        // `shadowed_default_prefixes`) is read as `data.<package>.<name>`.
        let (policy, prefix) = (&self.policy.inner, &current_pkg_prefix);
        if policy.shadowed_default_prefixes.contains(prefix) {
            let path = policy.rule_path_components.get(prefix);
            let fields = path.into_iter().flatten().skip(1).cloned();
            let fields = fields.map(AccessComponent::Field);
            let components = fields.chain(chain.components.iter().cloned()).collect();
            let data = ReferenceRoot::Variable("data".to_string());
            let data_chain = ReferenceChain {
                root: data,
                components,
            };
            return self.compile_data_chain(&data_chain, span);
        }

        // Build static path for rule matching
        let mut static_fields = Vec::new();
        for component in &chain.components {
            match component {
                AccessComponent::Field(field) => static_fields.push(field.as_str()),
                AccessComponent::Expression(_) => break, // Stop at first dynamic component
            }
        }

        let read =
            self.compile_shadowed_default_read(&current_pkg_prefix, &chain.components, span)?;
        if let Some(value) = read {
            return Ok(value);
        }

        // Try to find the longest matching rule prefix
        for i in (0..=static_fields.len()).rev() {
            let mut rule_candidate = current_pkg_prefix.clone();
            for field in static_fields.iter().take(i) {
                rule_candidate =
                    append_path_component(&rule_candidate, field).map_err(CompilerError::from)?;
            }

            // A shadowed default's rule produces its base's value (see above).
            if self
                .policy
                .inner
                .shadowed_defaults
                .contains_key(&rule_candidate)
            {
                continue;
            }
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
                    return self.compile_chain_access(rule_result_reg, remaining_components, span);
                }

                return Ok(rule_result_reg);
            }
        }

        // A prefix of rules with dotted names, such as `a` for `a.b := 1`, is read like a package.
        let inner = &self.policy.inner;
        if inner.rules.contains_key(&current_pkg_prefix)
            || inner.default_rules.contains_key(&current_pkg_prefix)
        {
            if let Some(parts) = inner.rule_path_components.get(&current_pkg_prefix) {
                let components = parts
                    .iter()
                    .skip(1)
                    .cloned()
                    .map(AccessComponent::Field)
                    .chain(chain.components.iter().cloned())
                    .collect();
                let data_chain = ReferenceChain {
                    root: ReferenceRoot::Variable("data".to_string()),
                    components,
                };
                return self.compile_data_chain(&data_chain, span);
            }
        }

        // No rule found; fall back to module-level imports.
        let import_key =
            append_path_component(&self.current_package, root).map_err(CompilerError::from)?;
        if let Some(import_expr) = self
            .policy
            .inner
            .imports
            .get(&(self.current_module_index, import_key))
        {
            // Compile the fields as part of the import's ref, so only that part of its target is evaluated.
            let mut import_chain = parse_reference_chain(import_expr)?;
            import_chain
                .components
                .extend(chain.components.iter().cloned());
            if let ReferenceRoot::Variable(import_root) = &import_chain.root {
                match import_root.as_str() {
                    "data" => return self.compile_data_chain(&import_chain, span),
                    "input" => return self.compile_input_chain(&import_chain, span),
                    _ => {}
                }
            }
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

    /// Reads the longest path that `components` select beneath `path` that is a shadowed default
    /// (see `ShadowedDefault`), i.e. calls the rules that can produce it, selects the path in
    /// their value, and then the rest of `components`. Keys are read as written: `p[true].s`
    /// reads the key `true` and `p["true"].s` the key `"true"`, although both name one path.
    /// The base and rules are found for the default's key types, so if they differ for the
    /// read's (see `ShadowedDefault::reads`), the path is skipped.
    /// Returns `None` if there is no such path whose rules can be compiled as one rule, so that
    /// the reference is compiled as if it had no default.
    fn compile_shadowed_default_read(
        &mut self,
        path: &str,
        components: &[AccessComponent],
        span: &Span,
    ) -> Result<Option<Register>> {
        let policy = self.policy;
        if policy.inner.shadowed_defaults.is_empty() {
            return Ok(None);
        }
        let mut paths = vec![path.to_string()];
        let mut keys = vec![];
        for component in components {
            let mut next = paths.last().cloned().unwrap_or_default();
            let key = match component {
                AccessComponent::Field(field) => {
                    next = append_path_component(&next, field).map_err(CompilerError::from)?;
                    Value::from(field.as_str())
                }
                AccessComponent::Expression(index) => match index.as_ref() {
                    Expr::Number {
                        span: key_span,
                        value,
                        ..
                    }
                    | Expr::Bool {
                        span: key_span,
                        value,
                        ..
                    }
                    | Expr::Null {
                        span: key_span,
                        value,
                        ..
                    } => {
                        next.push('.');
                        next.push_str(key_span.text());
                        value.clone()
                    }
                    _ => break,
                },
            };
            paths.push(next);
            keys.push(key);
        }
        for (consumed, candidate) in paths.iter().enumerate().rev() {
            let Some(shadowed) = policy.inner.shadowed_defaults.get(candidate) else {
                continue;
            };
            // The read's keys from the base on, e.g. `[true, "s"]` of `p[true].s` beneath `p`.
            let (above, read) =
                keys[..consumed].split_at(consumed.saturating_sub(shadowed.keys.len()));
            if !shadowed.reads(above, read) {
                continue;
            }
            // Share the base's rule, and its cached value, if it has no other rules.
            let base = &shadowed.base;
            let same_rules = policy.inner.rules.get(base) == Some(&shadowed.rules);
            let base_index = same_rules.then(|| self.get_or_assign_rule_index(base).ok());
            let path_index = || self.get_or_assign_rule_index(candidate).ok();
            let Some(rule_index) = base_index.flatten().or_else(path_index) else {
                continue;
            };
            // Keys above `components` (the package and the root) are strings, like the record's.
            let unread = shadowed.keys.len().saturating_sub(read.len());
            let read_keys: Vec<Value> = shadowed.keys[..unread]
                .iter()
                .chain(read)
                .cloned()
                .collect();
            let dest = self.alloc_register()?;
            self.emit_instruction(Instruction::CallRule { dest, rule_index }, span);
            let value = self.emit_index_literals(dest, &read_keys, Some(span));
            return self
                .compile_chain_access(value, &components[consumed..], span)
                .map(Some);
        }
        Ok(None)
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

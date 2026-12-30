// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![allow(
    clippy::redundant_pub_crate,
    clippy::unused_trait_names,
    clippy::pattern_type_mismatch
)]

//! Functions responsible for building destructuring plans.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::ast::{Expr, ExprRef};
use crate::compiler::destructuring_planner::context::OverlayBindingContext;
use crate::compiler::destructuring_planner::utils::extract_literal_key;
use crate::compiler::destructuring_planner::{
    DestructuringPlan, ScopingMode, VariableBindingContext,
};

/// Create a destructuring plan for an expression using a variable binding context.
pub fn create_destructuring_plan<T: VariableBindingContext>(
    expr: &ExprRef,
    context: &T,
    scoping: ScopingMode,
) -> Option<DestructuringPlan> {
    let mut newly_bound = BTreeSet::new();
    create_destructuring_plan_with_tracking(expr, context, scoping, &mut newly_bound)
}

/// Create a destructuring plan while tracking newly bound variables.
pub(crate) fn create_destructuring_plan_with_tracking<T: VariableBindingContext>(
    expr: &ExprRef,
    context: &T,
    scoping: ScopingMode,
    newly_bound: &mut BTreeSet<String>,
) -> Option<DestructuringPlan> {
    let overlay = OverlayBindingContext {
        base: context,
        newly_bound,
    };

    match expr.as_ref() {
        // Variable binding
        Expr::Var { span: name, .. } => {
            if name.text() == "_" {
                return Some(DestructuringPlan::Ignore);
            }
            if overlay.is_var_unbound(name.text(), scoping) {
                newly_bound.insert(name.text().to_string());
                Some(DestructuringPlan::Var(name.clone()))
            } else if scoping == ScopingMode::AllowShadowing
                && matches!(name.text(), "input" | "data")
            {
                // An expression with this name reads the document, not the new variable.
                None
            } else {
                // Already bound - treat as equality check
                Some(DestructuringPlan::EqualityExpr(expr.clone()))
            }
        }

        Expr::String { value, .. }
        | Expr::RawString { value, .. }
        | Expr::Number { value, .. }
        | Expr::Bool { value, .. }
        | Expr::Null { value, .. } => Some(DestructuringPlan::EqualityValue(value.clone())),

        // Array destructuring
        Expr::Array { items, .. } => {
            let mut element_plans = Vec::new();
            for item in items {
                if let Some(plan) =
                    create_destructuring_plan_with_tracking(item, context, scoping, newly_bound)
                {
                    element_plans.push(plan);
                } else {
                    // If any element can't be destructured, fail the whole array
                    return None;
                }
            }
            Some(DestructuringPlan::Array { element_plans })
        }

        // Object destructuring
        Expr::Object { fields, .. } => {
            // Plan the fields in the order in which they are matched, literal keys
            // first, so that a repeated variable is bound before it is compared.
            let mut literal_fields = BTreeMap::new();
            let mut other_fields = Vec::new();
            for (_, key_expr, value_expr) in fields {
                if let Some(key_value) = extract_literal_key(key_expr) {
                    literal_fields.insert(key_value, value_expr);
                } else {
                    other_fields.push((key_expr, value_expr));
                }
            }

            let mut field_plans = BTreeMap::new();
            for (key_value, value_expr) in literal_fields {
                let value_plan = create_destructuring_plan_with_tracking(
                    value_expr,
                    context,
                    scoping,
                    newly_bound,
                )?;
                field_plans.insert(key_value, value_plan);
            }

            let mut dynamic_fields = Vec::new();
            for (key_expr, value_expr) in other_fields {
                let value_plan = create_destructuring_plan_with_tracking(
                    value_expr,
                    context,
                    scoping,
                    newly_bound,
                )?;
                dynamic_fields.push((key_expr.clone(), value_plan));
            }

            Some(DestructuringPlan::Object {
                field_plans,
                dynamic_fields,
            })
        }

        // For all others, treat as equality checks
        _ => Some(DestructuringPlan::EqualityExpr(expr.clone())),
    }
}

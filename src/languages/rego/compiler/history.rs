// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Lowering of `history.require(request, language)` / `history.forbid(...)`
//! over named record fields into one history-table rule evaluated by a single `HistoryStep`.

#![allow(clippy::pattern_type_mismatch)]

use super::{Compiler, CompilerError, Register, Result, SpannedCompilerError};
use crate::ast::{ArithOp, BinOp, BoolOp, Expr, ExprRef};
use crate::languages::history_table::table_rule;
use crate::lexer::Span;
use crate::rvm::instructions::HistoryStepParams;
use crate::rvm::program::HistoryTable;
use crate::rvm::Instruction;
use crate::value::Value;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr,
    Value as RecordValue,
};

/// Maximum number of history events one `HistoryStep` dispatch consumes.
pub const HISTORY_BATCH_SIZE: u32 = 256;

pub(super) fn history_mode(path: &str) -> Option<RuleMode> {
    match path {
        "history.require" => Some(RuleMode::Require),
        "history.forbid" => Some(RuleMode::Forbid),
        _ => None,
    }
}

impl Compiler<'_> {
    pub(super) fn compile_history_rule(
        &mut self,
        mode: RuleMode,
        params: &[ExprRef],
        span: &Span,
    ) -> Result<Register> {
        let [request, language] = params else {
            return Err(general(
                "history.require and history.forbid take two arguments: a request pattern and a history expression",
            )
            .at(span));
        };
        let rule = Rule::new(mode, lower_request(request)?, lower_language(language)?);
        let table_rule = table_rule(&rule)
            .map_err(|error| general(format!("invalid history rule: {error}")).at(span))?;
        rule.dispose();
        if self.program.history_tables.is_empty() {
            self.program
                .add_history_table(HistoryTable { rules: Vec::new() });
        }
        let rules = &mut self
            .program
            .history_tables
            .first_mut()
            .ok_or_else(|| general("missing history table").at(span))?
            .rules;
        let rule_index =
            u16::try_from(rules.len()).map_err(|_| general("too many history rules").at(span))?;
        rules.push(table_rule);
        let dest = self.alloc_register()?;
        let params_index = self.program.add_history_step_params(HistoryStepParams {
            table: 0,
            rule: rule_index,
            batch_size: HISTORY_BATCH_SIZE,
            dest,
        });
        self.emit_instruction(Instruction::HistoryStep { params_index }, span);
        Ok(dest)
    }
}

fn general(message: impl Into<String>) -> CompilerError {
    CompilerError::General {
        message: message.into(),
    }
}

fn invalid(expr: &Expr, message: impl Into<String>) -> SpannedCompilerError {
    general(message).at(expr.span())
}

fn text(value: &Value) -> Option<&str> {
    match value {
        Value::String(text) => Some(text),
        _ => None,
    }
}

fn var_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Var { value, .. } => text(value),
        _ => None,
    }
}

fn string_literal(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::String { value, .. } | Expr::RawString { value, .. } => text(value),
        _ => None,
    }
}

/// A string literal or a 64-bit signed integer literal.
fn constant(expr: &Expr) -> Option<RecordValue> {
    match expr {
        Expr::Number {
            value: Value::Number(number),
            ..
        } => number.as_i64().map(RecordValue::Int),
        _ => string_literal(expr).map(RecordValue::str),
    }
}

/// A request variable usable on the right of a comparison or as a request field value.
fn variable(expr: &Expr) -> Option<&str> {
    var_name(expr).filter(|name| !matches!(*name, "_" | "any"))
}

fn lower_request(expr: &Expr) -> Result<Head> {
    const SHAPE: &str = "request pattern must be an object with string field names";
    let Expr::Object { fields, .. } = expr else {
        return Err(invalid(expr, SHAPE));
    };
    let mut slots: Vec<(String, Pattern)> = Vec::new();
    for (_, key, value) in fields {
        let name = string_literal(key).ok_or_else(|| invalid(key, SHAPE))?;
        if slots.iter().any(|(field, _)| field == name) {
            return Err(invalid(key, format!("duplicate request field `{name}`")));
        }
        let pattern = if let Some(value) = constant(value) {
            Pattern::Constant(value)
        } else {
            match var_name(value) {
                // `$` never occurs in Rego identifiers, so `_` binds an unreachable variable.
                Some("_") => Pattern::variable(format!("${name}")),
                Some("any") => {
                    return Err(invalid(
                        value,
                        "variable `any` names the universal history; rename it",
                    ));
                }
                Some(variable) => Pattern::variable(variable),
                None => {
                    return Err(invalid(
                        value,
                        format!(
                            "request field `{name}` must be a string or integer constant or a variable"
                        ),
                    ));
                }
            }
        };
        slots.push((name.into(), pattern));
    }
    Ok(Head::new(slots))
}

fn lower_language(expr: &Expr) -> Result<RegexExpr> {
    Ok(match expr {
        Expr::Var { .. } => match var_name(expr) {
            Some("any") => RegexExpr::all(),
            name => {
                return Err(invalid(
                    expr,
                    format!(
                        "unknown name `{}` in history expression",
                        name.unwrap_or_default()
                    ),
                ));
            }
        },
        Expr::Bool {
            value: Value::Bool(value),
            ..
        } => RegexExpr::test(if *value {
            TestExpr::true_test()
        } else {
            TestExpr::false_test()
        }),
        Expr::Set { items, .. } => RegexExpr::test(TestExpr::and(
            items
                .iter()
                .map(|item| lower_atom(item))
                .collect::<Result<Vec<_>>>()?,
        )),
        Expr::Array { items, .. } => RegexExpr::concat(
            items
                .iter()
                .map(|item| lower_language(item))
                .collect::<Result<Vec<_>>>()?,
        ),
        Expr::BinExpr { op, lhs, rhs, .. } => {
            let pair = [lower_language(lhs)?, lower_language(rhs)?];
            match op {
                BinOp::Union => RegexExpr::union(pair),
                BinOp::Intersection => RegexExpr::intersect(pair),
            }
        }
        Expr::ArithExpr {
            op: ArithOp::Sub,
            lhs,
            rhs,
            ..
        } => RegexExpr::intersect([
            lower_language(lhs)?,
            RegexExpr::complement(lower_language(rhs)?),
        ]),
        Expr::Call { fcn, params, .. } if var_name(fcn) == Some("star") => {
            let [inner] = params.as_slice() else {
                return Err(invalid(expr, "star takes one argument"));
            };
            RegexExpr::star(lower_language(inner)?)
        }
        // `set()` is the empty set literal: one event with no constraint.
        Expr::Call { fcn, params, .. } if var_name(fcn) == Some("set") && params.is_empty() => {
            RegexExpr::test(TestExpr::and([]))
        }
        _ => {
            return Err(invalid(
                expr,
                "unsupported history expression; expected any, true, false, a set of comparisons, an array, a | b, a & b, a - b, or star(a)",
            ));
        }
    })
}

fn lower_atom(expr: &Expr) -> Result<TestExpr> {
    const SHAPE: &str = "comparison must be `field == term` or `field != term`";
    let Expr::BoolExpr { op, lhs, rhs, .. } = expr else {
        return Err(invalid(expr, SHAPE));
    };
    let comparison = match op {
        BoolOp::Eq => Comparison::Eq,
        BoolOp::Ne => Comparison::Neq,
        _ => return Err(invalid(expr, SHAPE)),
    };
    let field = var_name(lhs)
        .filter(|name| !matches!(*name, "_" | "any"))
        .ok_or_else(|| invalid(expr, SHAPE))?;
    let pattern = if let Some(value) = constant(rhs) {
        Pattern::Constant(value)
    } else {
        Pattern::variable(variable(rhs).ok_or_else(|| {
            invalid(
                rhs,
                "comparison term must be a string or integer constant or a request variable",
            )
        })?)
    };
    Ok(TestExpr::atom(comparison, AtomPattern::new(field, pattern)))
}

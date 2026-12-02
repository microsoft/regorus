// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

#![allow(
    clippy::arithmetic_side_effects,
    clippy::shadow_unrelated,
    clippy::pattern_type_mismatch,
    clippy::as_conversions
)] // small arithmetic checks are intentional

pub(crate) mod depth;
#[cfg(feature = "rvm")]
pub(crate) mod diagnostic;
#[cfg(any(feature = "jsonschema", feature = "rvm"))]
pub(crate) mod json;
pub mod limits;

use crate::ast::*;
use crate::builtins::*;
use crate::lexer::SourceStr;
use crate::number::Number;
use crate::parser::Parser;
use crate::*;

use alloc::collections::BTreeMap;

use anyhow::{bail, Result};
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PathComponent {
    String(String),
    Number(Number),
    Bool(bool),
    Null,
    Raw(String),
}

impl PathComponent {
    pub(crate) const fn as_str(&self) -> Option<&str> {
        match *self {
            Self::String(ref value) | Self::Raw(ref value) => Some(value.as_str()),
            Self::Number(_) | Self::Bool(_) | Self::Null => None,
        }
    }

    pub(crate) fn to_value(&self) -> Value {
        match self {
            Self::String(value) | Self::Raw(value) => Value::String(value.as_str().into()),
            Self::Number(value) => Value::Number(value.clone()),
            Self::Bool(value) => Value::Bool(*value),
            Self::Null => Value::Null,
        }
    }

    pub(crate) fn from_value(value: &Value) -> Option<Self> {
        match value {
            Value::String(s) => Some(Self::String(s.as_ref().to_string())),
            Value::Number(n) => Some(Self::Number(n.clone())),
            Value::Bool(b) => Some(Self::Bool(*b)),
            Value::Null => Some(Self::Null),
            _ => None,
        }
    }
}

pub(crate) fn format_canonical_number(number: &Number) -> String {
    if let Number::Float(f) = *number {
        if f == 0.0 {
            return "0".to_string();
        }
        if f.is_finite() {
            let bits = f.to_bits();
            let negative = (bits >> 63) != 0;
            let biased_exp = ((bits >> 52) & 0x7ff) as u32;
            if let Some(exp) = biased_exp.checked_sub(1023) {
                let mantissa = (bits & 0x000f_ffff_ffff_ffff) | (1_u64 << 52);
                if let Some(shift) = exp.checked_sub(52) {
                    let mut integer = num_bigint::BigInt::from(mantissa) << (shift as usize);
                    if negative {
                        integer = -integer;
                    }
                    return integer.to_string();
                } else if let Some(shift) = 52_u32.checked_sub(exp) {
                    let frac_mask = (1_u64 << shift).wrapping_sub(1);
                    if (mantissa & frac_mask) == 0 {
                        let magnitude = mantissa >> shift;
                        return if negative {
                            format!("-{magnitude}")
                        } else {
                            magnitude.to_string()
                        };
                    }
                }
            }
        }
    }
    number.format_decimal()
}

fn is_identifier_component(component: &str) -> bool {
    let mut bytes = component.bytes();
    matches!(bytes.next(), Some(first) if first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

pub(crate) fn append_path_component(path: &str, component: &str) -> Result<String> {
    let mut path = path.to_string();
    append_path_component_to(&mut path, component)?;
    Ok(path)
}

fn append_path_component_to(path: &mut String, component: &str) -> Result<()> {
    if is_identifier_component(component) {
        if !path.is_empty() {
            path.push('.');
        }
        path.push_str(component);
    } else {
        let literal = Value::from(component).to_json_str()?;
        path.push('[');
        path.push_str(&literal);
        path.push(']');
    }
    Ok(())
}

fn append_bracketed_scalar_to(path: &mut String, literal: &str) {
    path.push('[');
    path.push_str(literal);
    path.push(']');
}

fn append_raw_path_component_to(path: &mut String, component: &str) {
    if !path.is_empty() {
        path.push('.');
    }
    path.push_str(component);
}

pub(crate) fn append_path_value_component(path: &str, component: &Value) -> Result<String> {
    let mut result = path.to_string();
    match component {
        Value::String(value) => append_path_component_to(&mut result, value.as_ref())?,
        Value::Number(number) => {
            let formatted = format_canonical_number(number);
            append_bracketed_scalar_to(&mut result, &formatted);
        }
        Value::Bool(value) => {
            append_bracketed_scalar_to(&mut result, if *value { "true" } else { "false" });
        }
        Value::Null => append_bracketed_scalar_to(&mut result, "null"),
        value => {
            if result.is_empty() {
                result.push_str(&value.to_string());
            } else {
                result.push('.');
                result.push_str(&value.to_string());
            }
        }
    }
    Ok(result)
}

pub(crate) fn format_path_components(components: &[PathComponent]) -> Result<String> {
    let mut path = String::new();
    for component in components {
        match component {
            PathComponent::String(value) => append_path_component_to(&mut path, value)?,
            PathComponent::Number(number) => {
                let formatted = format_canonical_number(number);
                append_bracketed_scalar_to(&mut path, &formatted);
            }
            PathComponent::Bool(value) => {
                append_bracketed_scalar_to(&mut path, if *value { "true" } else { "false" });
            }
            PathComponent::Null => append_bracketed_scalar_to(&mut path, "null"),
            PathComponent::Raw(value) => append_raw_path_component_to(&mut path, value),
        }
    }
    Ok(path)
}

pub(crate) fn format_string_path(components: &[&str]) -> Result<String> {
    let mut path = String::new();
    for component in components {
        append_path_component_to(&mut path, component)?;
    }
    Ok(path)
}

pub(crate) fn split_canonical_path_root(path: &str) -> Option<(&str, &str)> {
    let root_end = path.find(['.', '[']).unwrap_or(path.len());
    if root_end == 0 {
        return None;
    }
    Some(path.split_at(root_end))
}

pub(crate) fn get_rule_path_components(refr: &Expr) -> Result<Vec<PathComponent>> {
    let mut spine = Vec::new();
    let mut expression = refr;
    loop {
        spine.push(expression);
        match expression {
            Expr::RefDot { refr, .. } | Expr::RefBrack { refr, .. } => expression = refr,
            Expr::Var { .. } => break,
            _ => bail!(expression.span().error("internal error: not a simple ref")),
        }
        crate::utils::limits::check_memory_limit_if_needed()?;
    }
    let mut components = Vec::new();
    for expression in spine.into_iter().rev() {
        match expression {
            Expr::Var { span, .. } => {
                components.push(PathComponent::String(span.text().to_string()));
            }
            Expr::RefDot { field, .. } => {
                components.push(PathComponent::String(field.0.text().to_string()));
            }
            Expr::RefBrack { index, .. } => match index.as_ref() {
                Expr::String { value, .. } => components.push(PathComponent::String(
                    value.as_string()?.as_ref().to_string(),
                )),
                Expr::Number { value, .. } => {
                    components.push(PathComponent::Number(value.as_number()?.clone()));
                }
                Expr::Bool { value, .. } => {
                    components.push(PathComponent::Bool(*value.as_bool()?));
                }
                Expr::Null { .. } => {
                    components.push(PathComponent::Null);
                }
                _ => {
                    let index_components = Parser::get_path_ref_components(index)?;
                    components.extend(
                        index_components
                            .iter()
                            .map(|component| PathComponent::Raw(component.text().to_string())),
                    );
                }
            },
            _ => bail!(expression.span().error("internal error: not a simple ref")),
        }
    }
    Ok(components)
}

pub fn get_path_string(refr: &Expr, document: Option<&str>) -> Result<String> {
    let mut components = Vec::new();
    let mut expression = refr;
    loop {
        match expression {
            Expr::Var { span, .. } => {
                components.push(PathComponent::String(span.text().to_string()));
                break;
            }
            Expr::RefDot { refr, field, .. } => {
                components.push(PathComponent::String(field.0.text().to_string()));
                expression = refr;
            }
            Expr::RefBrack { refr, index, .. } => {
                if let Expr::String { value, .. } = index.as_ref() {
                    components.push(PathComponent::String(
                        value.as_string()?.as_ref().to_string(),
                    ));
                }
                expression = refr;
            }
            _ => bail!(expression.span().error("internal error: not a simple ref")),
        }
        crate::utils::limits::check_memory_limit_if_needed()?;
    }

    let mut path = document.unwrap_or_default().to_string();
    for component in components.into_iter().rev() {
        if let PathComponent::String(component) = component {
            append_path_component_to(&mut path, &component)?;
        }
    }
    Ok(path)
}

pub type FunctionTable = BTreeMap<String, (Vec<Ref<Rule>>, u8, Ref<Module>)>;

fn get_extra_arg_impl(
    expr: &Expr,
    module: Option<&str>,
    functions: &FunctionTable,
) -> Result<Option<Ref<Expr>>> {
    if let Expr::Call { fcn, params, .. } = expr {
        let full_path = get_path_string(fcn, module)?;
        let n_args = if let Some((_, n_args, _)) = functions.get(&full_path) {
            *n_args
        } else {
            let path = get_path_string(fcn, None)?;
            if let Some((_, n_args, _)) = functions.get(&path) {
                *n_args
            } else if let Some((_, n_args)) = BUILTINS.get(path.as_str()) {
                *n_args
            } else {
                return Ok(None);
            }
        };
        if (n_args as usize) + 1 == params.len() {
            return Ok(params.last().cloned());
        }
    }
    Ok(None)
}

pub fn get_extra_arg(
    expr: &Expr,
    module: Option<&str>,
    functions: &FunctionTable,
) -> Option<Ref<Expr>> {
    get_extra_arg_impl(expr, module, functions).unwrap_or_default()
}

pub fn gather_functions(modules: &[Ref<Module>]) -> Result<FunctionTable> {
    let mut table = FunctionTable::new();

    for module in modules {
        let module_path = get_path_string(&module.package.refr, Some("data"))?;
        for rule in &module.policy {
            if let Rule::Spec {
                span,
                head: RuleHead::Func { refr, args, .. },
                ..
            } = rule.as_ref()
            {
                let full_path = get_path_string(refr, Some(module_path.as_str()))?;

                if let Some((functions, arity, _)) = table.get_mut(&full_path) {
                    if args.len() as u8 != *arity {
                        bail!(span.error(
                            format!("{full_path} was previously defined with {arity} arguments.")
                                .as_str()
                        ));
                    }
                    functions.push(rule.clone());
                } else {
                    table.insert(
                        full_path,
                        (vec![rule.clone()], args.len() as u8, module.clone()),
                    );
                }
            }
        }
    }
    Ok(table)
}

pub fn get_root_var(mut expr: &Expr) -> Result<SourceStr> {
    let empty = expr.span().source_str().clone_empty();
    loop {
        match expr {
            Expr::Var { span: v, .. } => return Ok(v.source_str()),
            Expr::RefDot { refr, .. } | Expr::RefBrack { refr, .. } => expr = refr,
            _ => return Ok(empty),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::append_path_component;
    use alloc::format;
    use anyhow::Result;

    #[test]
    fn path_component_formatting_matches_rego_identifier_grammar() -> Result<()> {
        let cases = [
            ("ordinary_name_9", "data.ordinary_name_9"),
            ("if", "data.if"),
            ("9ordinary", r#"data["9ordinary"]"#),
            ("with-hyphen", r#"data["with-hyphen"]"#),
            ("a.b", r#"data["a.b"]"#),
            (r#"escaped".dot"#, r#"data["escaped\".dot"]"#),
            ("", r#"data[""]"#),
            ("éclair", r#"data["éclair"]"#),
        ];

        for (component, expected) in cases {
            let actual = append_path_component("data", component)?;
            if actual != expected {
                return Err(anyhow::Error::msg(format!(
                    "expected {expected}, got {actual}"
                )));
            }
        }

        Ok(())
    }
}

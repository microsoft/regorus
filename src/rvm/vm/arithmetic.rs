// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// `pattern_type_mismatch` requires explicit `&`+`ref` patterns for tuple matches
// on (&Value, &Value), which conflicts with `needless_borrowed_reference`.
// Disable both to keep patterns consistent within this file.
#![allow(clippy::pattern_type_mismatch, clippy::needless_borrowed_reference)]

use crate::number::Number;
use crate::value::Value;

use super::errors::{Result, VmError};
use super::machine::RegoVM;

impl RegoVM {
    /// Add two values using interpreter's arithmetic logic
    pub(super) fn add_values(&self, a: &Value, b: &Value) -> Result<Value> {
        match (a, b) {
            (&Value::Number(ref x), &Value::Number(ref y)) => Ok(Value::from(x.add(y)?)),
            // Like other builtins, operand type errors are undefined unless strict.
            _ if !self.strict_builtin_errors => Ok(Value::Undefined),
            _ => Err(VmError::InvalidAddition {
                left: a.clone().into(),
                right: b.clone().into(),
                pc: self.pc,
            }),
        }
    }

    /// Subtract two values using interpreter's arithmetic logic
    pub(super) fn sub_values(&self, a: &Value, b: &Value) -> Result<Value> {
        match (a, b) {
            (&Value::Number(ref x), &Value::Number(ref y)) => Ok(Value::from(x.sub(y)?)),
            (&Value::Set(ref left), &Value::Set(ref right)) => {
                Ok(Value::from(left.difference(right)))
            }
            // Like other builtins, operand type errors are undefined unless strict.
            _ if !self.strict_builtin_errors => Ok(Value::Undefined),
            _ => Err(VmError::InvalidSubtraction {
                left: a.clone().into(),
                right: b.clone().into(),
                pc: self.pc,
            }),
        }
    }

    /// Multiply two values using interpreter's arithmetic logic
    pub(super) fn mul_values(&self, a: &Value, b: &Value) -> Result<Value> {
        match (a, b) {
            (&Value::Number(ref x), &Value::Number(ref y)) => Ok(Value::from(x.mul(y)?)),
            // Like other builtins, operand type errors are undefined unless strict.
            _ if !self.strict_builtin_errors => Ok(Value::Undefined),
            _ => Err(VmError::InvalidMultiplication {
                left: a.clone().into(),
                right: b.clone().into(),
                pc: self.pc,
            }),
        }
    }

    /// Divide two values using interpreter's arithmetic logic
    pub(super) fn div_values(&self, a: &Value, b: &Value) -> Result<Value> {
        match (a, b) {
            (&Value::Number(ref x), &Value::Number(ref y)) => {
                if *y == Number::from(0_u64) {
                    if self.strict_builtin_errors {
                        return Err(VmError::InvalidDivision {
                            left: a.clone().into(),
                            right: b.clone().into(),
                            pc: self.pc,
                        });
                    }
                    return Ok(Value::Undefined);
                }

                Ok(Value::from(x.clone().divide(y)?))
            }
            // Like other builtins, operand type errors are undefined unless strict.
            _ if !self.strict_builtin_errors => Ok(Value::Undefined),
            _ => Err(VmError::InvalidDivision {
                left: a.clone().into(),
                right: b.clone().into(),
                pc: self.pc,
            }),
        }
    }

    /// Modulo two values using interpreter's arithmetic logic
    pub(super) fn mod_values(&self, a: &Value, b: &Value) -> Result<Value> {
        match (a, b) {
            (&Value::Number(ref x), &Value::Number(ref y)) => {
                if *y == Number::from(0_u64) {
                    if self.strict_builtin_errors {
                        return Err(VmError::InvalidModulo {
                            left: a.clone().into(),
                            right: b.clone().into(),
                            pc: self.pc,
                        });
                    }
                    return Ok(Value::Undefined);
                }

                if !x.is_integer() || !y.is_integer() {
                    if !self.strict_builtin_errors {
                        return Ok(Value::Undefined);
                    }
                    return Err(VmError::ModuloOnFloat {
                        left: a.clone().into(),
                        right: b.clone().into(),
                        pc: self.pc,
                    });
                }

                Ok(Value::from(x.clone().modulo(y)?))
            }
            // Like other builtins, operand type errors are undefined unless strict.
            _ if !self.strict_builtin_errors => Ok(Value::Undefined),
            _ => Err(VmError::InvalidModulo {
                left: a.clone().into(),
                right: b.clone().into(),
                pc: self.pc,
            }),
        }
    }

    pub(super) const fn to_bool(&self, value: &Value) -> Option<bool> {
        match *value {
            Value::Bool(b) => Some(b),
            Value::Null if !self.strict_builtin_errors => Some(true),
            _ => None,
        }
    }
}

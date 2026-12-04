// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use alloc::format;
use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use core::str::FromStr as _;

use super::super::metadata::ProgramMetadata;
use super::super::types::{BuiltinInfo, RuleInfo, SourceFile, SpanInfo};
use super::Program;
use crate::number::Number;
use crate::rvm::instructions::InstructionData;
use crate::rvm::Instruction;
use crate::value::Value;
use indexmap::IndexMap;

const MAX_RULE_TREE_JSON_DEPTH: usize = crate::utils::depth::MAX_DEPTH + 4;
const EXACT_NUMBER_KEY_FIELD: &str = "$number";

fn serialize_rule_tree_key(key: &Value) -> Result<serde_json::Value, String> {
    match *key {
        Value::Number(ref n) => {
            if let Ok(json_num) = serde_json::to_value(n) {
                if serde_json::from_value::<Value>(json_num.clone())
                    .ok()
                    .as_ref()
                    == Some(key)
                {
                    return Ok(json_num);
                }
            }
            let mut tagged = serde_json::Map::with_capacity(1);
            tagged.insert(
                EXACT_NUMBER_KEY_FIELD.to_string(),
                serde_json::Value::String(crate::utils::format_canonical_number(n)),
            );
            Ok(serde_json::Value::Object(tagged))
        }
        Value::String(_) | Value::Bool(_) | Value::Null => {
            serde_json::to_value(key).map_err(|e| format!("JSON serialization failed: {e}"))
        }
        _ => Err("JSON serialization failed: rule_tree key must be a scalar value".to_string()),
    }
}

fn deserialize_rule_tree_key(key_json: &serde_json::Value) -> Result<Value, String> {
    match *key_json {
        serde_json::Value::Object(ref map) if map.len() == 1 => {
            if let Some(num_str) = map.get(EXACT_NUMBER_KEY_FIELD).and_then(|v| v.as_str()) {
                let number = Number::from_str(num_str).map_err(|_| {
                    format!("Rule tree deserialization failed: invalid number key '{num_str}'")
                })?;
                return Ok(Value::Number(number));
            }
            Err(
                "Rule tree deserialization failed: rule_tree key must be a scalar value"
                    .to_string(),
            )
        }
        serde_json::Value::String(_)
        | serde_json::Value::Number(_)
        | serde_json::Value::Bool(_)
        | serde_json::Value::Null => serde_json::from_value::<Value>(key_json.clone())
            .map_err(|e| format!("Rule tree deserialization failed: {e}")),
        _ => Err(
            "Rule tree deserialization failed: rule_tree key must be a scalar value".to_string(),
        ),
    }
}

fn serialize_rule_tree_value(value: &Value, depth: usize) -> Result<serde_json::Value, String> {
    if depth > MAX_RULE_TREE_JSON_DEPTH {
        return Err(format!(
            "JSON serialization failed: rule_tree exceeds maximum nesting depth {MAX_RULE_TREE_JSON_DEPTH}"
        ));
    }

    match *value {
        Value::Object(ref map) => {
            let all_string_keys = map.keys().all(|k| matches!(*k, Value::String(_)));
            if all_string_keys {
                let mut obj = serde_json::Map::with_capacity(map.len());
                for (k, v) in map.iter() {
                    crate::utils::limits::check_memory_limit_if_needed()
                        .map_err(|e| format!("JSON serialization failed: {e}"))?;
                    let key = k
                        .as_string()
                        .map_err(|e| format!("JSON serialization failed: {e}"))?;
                    obj.insert(
                        key.as_ref().to_string(),
                        serialize_rule_tree_value(v, depth.saturating_add(1))?,
                    );
                }
                Ok(serde_json::Value::Object(obj))
            } else {
                let mut entries = Vec::with_capacity(map.len().saturating_mul(2));
                for (k, v) in map.iter() {
                    crate::utils::limits::check_memory_limit_if_needed()
                        .map_err(|e| format!("JSON serialization failed: {e}"))?;
                    let key_json = serialize_rule_tree_key(k)?;
                    let val_json = serialize_rule_tree_value(v, depth.saturating_add(1))?;
                    entries.push(key_json);
                    entries.push(val_json);
                }
                Ok(serde_json::Value::Array(entries))
            }
        }
        ref other => {
            serde_json::to_value(other).map_err(|e| format!("JSON serialization failed: {e}"))
        }
    }
}

fn deserialize_rule_tree_value(json: &serde_json::Value, depth: usize) -> Result<Value, String> {
    if depth > MAX_RULE_TREE_JSON_DEPTH {
        return Err(format!(
            "Rule tree deserialization failed: exceeds maximum nesting depth {MAX_RULE_TREE_JSON_DEPTH}"
        ));
    }

    match *json {
        serde_json::Value::Object(ref map) => {
            let mut obj = alloc::collections::BTreeMap::new();
            for (k, v) in map {
                crate::utils::limits::check_memory_limit_if_needed()
                    .map_err(|e| format!("Rule tree deserialization failed: {e}"))?;
                let val = deserialize_rule_tree_value(v, depth.saturating_add(1))?;
                if obj.insert(Value::from(k.as_str()), val).is_some() {
                    return Err(
                        "Rule tree deserialization failed: duplicate key in rule_tree".to_string(),
                    );
                }
            }
            Ok(Value::from(obj))
        }
        serde_json::Value::Array(ref entries) => {
            if entries.len() % 2 != 0 {
                return Err(
                    "Rule tree deserialization failed: expected even-length [key, value, ...] array"
                        .to_string(),
                );
            }
            let mut obj = alloc::collections::BTreeMap::new();
            for pair in entries.chunks_exact(2) {
                crate::utils::limits::check_memory_limit_if_needed()
                    .map_err(|e| format!("Rule tree deserialization failed: {e}"))?;
                let Some(key_json) = pair.first() else {
                    return Err("Rule tree deserialization failed: missing entry key".to_string());
                };
                let Some(val_json) = pair.get(1) else {
                    return Err("Rule tree deserialization failed: missing entry value".to_string());
                };
                let key = deserialize_rule_tree_key(key_json)?;
                let val = deserialize_rule_tree_value(val_json, depth.saturating_add(1))?;
                if obj.insert(key, val).is_some() {
                    return Err(
                        "Rule tree deserialization failed: duplicate key in rule_tree".to_string(),
                    );
                }
            }
            Ok(Value::from(obj))
        }
        ref other => serde_json::from_value::<Value>(other.clone())
            .map_err(|e| format!("Rule tree deserialization failed: {e}")),
    }
}

impl Program {
    /// Serialize to JSON format with complete program information and proper field names
    pub fn serialize_json(&self) -> Result<String, String> {
        self.validate_limits()?;
        self.validate_serialization_depth()?;
        // json! unwraps serialization errors, so convert fallible Value fields first.
        let annotations = serde_json::to_value(&self.metadata.annotations)
            .map_err(|e| format!("JSON serialization failed: {e}"))?;
        let literals = serde_json::to_value(&self.literals)
            .map_err(|e| format!("JSON serialization failed: {e}"))?;
        let rule_tree = serialize_rule_tree_value(&self.rule_tree, 0)?;
        let json_data = serde_json::json!({
            "metadata": {
                "compiler_version": self.metadata.compiler_version,
                "compiled_at": self.metadata.compiled_at,
                "source_info": self.metadata.source_info,
                "optimization_level": self.metadata.optimization_level,
                "rego_v0": self.rego_v0,
                "needs_runtime_recursion_check": self.needs_runtime_recursion_check,
                "has_host_await": self.has_host_await,
                "needs_recompilation": self.needs_recompilation,
                "language": self.metadata.language,
                "annotations": annotations
            },
            "program_structure": {
                "main_entry_point": self.main_entry_point,
                "max_rule_window_size": self.max_rule_window_size,
                "dispatch_window_size": self.dispatch_window_size,
            },
            "instructions": self.instructions,
            "instruction_data": {
                "loop_params": self.instruction_data.loop_params,
                "builtin_call_params": self.instruction_data.builtin_call_params,
                "function_call_params": self.instruction_data.function_call_params,
                "object_create_params": self.instruction_data.object_create_params,
                "array_create_params": self.instruction_data.array_create_params,
                "set_create_params": self.instruction_data.set_create_params,
                "virtual_data_document_lookup_params": self.instruction_data.virtual_data_document_lookup_params,
                "chained_index_params": self.instruction_data.chained_index_params,
                "comprehension_begin_params": self.instruction_data.comprehension_begin_params
            },
            "literals": literals,
            "builtin_info_table": self.builtin_info_table,
            "entry_points": self.entry_points,
            "sources": self.sources,
            "rule_infos": self.rule_infos,
            "instruction_spans": self.instruction_spans,
            "rule_tree": rule_tree
        });

        serde_json::to_string_pretty(&json_data)
            .map_err(|e| format!("JSON serialization failed: {}", e))
    }

    /// Deserialize program from JSON format
    pub fn deserialize_json(data: &str) -> Result<Program, String> {
        let json_data =
            crate::utils::json::from_str(data, crate::utils::depth::MAX_DEPTH.saturating_add(8))
                .map_err(|e| format!("JSON parsing failed: {e}"))?;

        let metadata = json_data
            .get("metadata")
            .ok_or("Missing metadata section")?;
        let compiler_version = metadata
            .get("compiler_version")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown")
            .to_string();
        let compiled_at = metadata
            .get("compiled_at")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown")
            .to_string();
        let source_info = metadata
            .get("source_info")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let optimization_level = metadata
            .get("optimization_level")
            .and_then(|v| v.as_u64())
            .and_then(|v| u8::try_from(v).ok())
            .unwrap_or(0);
        let language = metadata
            .get("language")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        #[allow(clippy::needless_borrowed_reference)]
        let annotations: alloc::collections::BTreeMap<String, Value> = match metadata
            .get("annotations")
        {
            Some(&serde_json::Value::Object(ref map)) => {
                let mut result = alloc::collections::BTreeMap::new();
                for (k, json_val) in map {
                    let val = serde_json::from_value::<Value>(json_val.clone())
                        .map_err(|e| format!("Annotation '{}' deserialization failed: {}", k, e))?;
                    result.insert(k.clone(), val);
                }
                result
            }
            _ => alloc::collections::BTreeMap::new(),
        };
        let rego_v0 = metadata
            .get("rego_v0")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        let needs_runtime_recursion_check = metadata
            .get("needs_runtime_recursion_check")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        let has_host_await = metadata
            .get("has_host_await")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        let needs_recompilation = metadata
            .get("needs_recompilation")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);

        let program_structure = json_data
            .get("program_structure")
            .ok_or("Missing program_structure section")?;
        let main_entry_point = program_structure
            .get("main_entry_point")
            .and_then(|v| v.as_u64())
            .and_then(|v| u32::try_from(v).ok())
            .unwrap_or(0);
        let max_rule_window_size = program_structure
            .get("max_rule_window_size")
            .and_then(|v| v.as_u64())
            .and_then(|v| u8::try_from(v).ok())
            .unwrap_or(0);
        let dispatch_window_size = program_structure
            .get("dispatch_window_size")
            .and_then(|v| v.as_u64())
            .and_then(|v| u8::try_from(v).ok())
            .unwrap_or(0);

        let instructions: Vec<Instruction> = serde_json::from_value(
            json_data
                .get("instructions")
                .ok_or("Missing instructions section")?
                .clone(),
        )
        .map_err(|e| format!("Failed to deserialize instructions: {}", e))?;

        let instruction_data_json = json_data
            .get("instruction_data")
            .ok_or("Missing instruction_data section")?;
        let instruction_data: InstructionData =
            serde_json::from_value(instruction_data_json.clone())
                .map_err(|e| format!("Failed to deserialize instruction_data: {}", e))?;

        let literals: Vec<Value> = json_data
            .get("literals")
            .map(|v| serde_json::from_value(v.clone()))
            .transpose()
            .map_err(|e| format!("Literals deserialization failed: {e}"))?
            .unwrap_or_default();

        let builtin_info_table: Vec<BuiltinInfo> = json_data
            .get("builtin_info_table")
            .map(|v| serde_json::from_value(v.clone()).unwrap_or_default())
            .unwrap_or_default();

        let entry_points: IndexMap<String, usize> = json_data
            .get("entry_points")
            .map(|v| serde_json::from_value(v.clone()).unwrap_or_default())
            .unwrap_or_default();

        let sources: Vec<SourceFile> = json_data
            .get("sources")
            .map(|v| serde_json::from_value(v.clone()).unwrap_or_default())
            .unwrap_or_default();

        let rule_infos: Vec<RuleInfo> = json_data
            .get("rule_infos")
            .map(|v| serde_json::from_value(v.clone()).unwrap_or_default())
            .unwrap_or_default();

        let instruction_spans: Vec<Option<SpanInfo>> = json_data
            .get("instruction_spans")
            .map(|v| serde_json::from_value(v.clone()).unwrap_or_default())
            .unwrap_or_default();

        let rule_tree: Value = json_data
            .get("rule_tree")
            .map(|v| deserialize_rule_tree_value(v, 0))
            .transpose()?
            .unwrap_or_else(Value::new_object);

        let mut program = Program {
            instructions,
            literals,
            instruction_data,
            builtin_info_table,
            entry_points,
            sources,
            rule_infos,
            instruction_spans,
            main_entry_point,
            max_rule_window_size,
            dispatch_window_size,
            metadata: ProgramMetadata {
                compiler_version,
                compiled_at,
                source_info,
                optimization_level,
                language,
                annotations,
            },
            rule_tree,
            resolved_builtins: Vec::new(),
            needs_runtime_recursion_check,
            has_host_await,
            needs_recompilation,
            rego_v0,
        };

        // Recompute has_host_await when it was not provided in the JSON input
        // or when the provided value is not a valid boolean.
        if json_data
            .get("metadata")
            .and_then(|m| m.get("has_host_await").and_then(|v| v.as_bool()))
            .is_none()
        {
            program.recompute_host_await_presence();
        }

        program.validate_limits()?;
        program.validate_serialization_depth()?;
        if !program.builtin_info_table.is_empty() {
            let _ = program.initialize_resolved_builtins();
        }

        Ok(program)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn deep_program_values_return_serialization_errors_without_panicking() {
        for field in 0..3 {
            for depth in [32, 33, 64, 65] {
                let mut value = Value::Null;
                for _ in 0..depth {
                    value = Value::from(vec![value]);
                }
                let mut program = Program::new();
                match field {
                    0 => program.literals.push(value),
                    1 => program.rule_tree = value,
                    _ => {
                        program.metadata.annotations.insert("deep".into(), value);
                    }
                }
                let result = program.serialize_json();
                if depth == 32 {
                    assert!(result.is_ok(), "depth {depth} failed");
                } else {
                    assert!(
                        matches!(result, Err(error) if error.contains("supported nesting limit 32"))
                    );
                }
            }
        }
    }
}

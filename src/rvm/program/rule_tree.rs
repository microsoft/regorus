// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use anyhow::Result as AnyResult;

use crate::value::Value;

use super::Program;

impl Program {
    /// Add a rule to the rule tree
    /// path: Package path components (e.g., ["p1", "p2"] for data.p1.p2.rule)
    /// rule_name: Rule name (e.g., "rule")
    /// rule_index: Index of the rule in rule_infos
    pub fn add_rule_to_tree(
        &mut self,
        path: &[String],
        rule_name: &str,
        rule_index: usize,
    ) -> AnyResult<()> {
        if path.len() >= Program::MAX_PATH_DEPTH {
            return Err(anyhow::anyhow!(
                "Rule path depth exceeds maximum ({} >= {})",
                path.len(),
                Program::MAX_PATH_DEPTH
            ));
        }

        let capacity = path.len().checked_add(1).unwrap_or(path.len());
        let mut full_path = Vec::with_capacity(capacity);
        full_path.extend(path.iter().map(|s| s.as_str()));
        full_path.push(rule_name);

        let target = self.rule_tree.make_or_get_value_mut(&full_path)?;
        *target = Value::Number(rule_index.into());

        Ok(())
    }

    /// Add a function to the rule tree unless a rule is already at or above its
    /// path, e.g. `p[x]` with functions in package `p`. Functions are in the tree
    /// only to detect conflicts with base data.
    pub fn add_function_to_tree(
        &mut self,
        path: &[String],
        function_name: &str,
        rule_index: usize,
    ) -> AnyResult<()> {
        let mut node = &self.rule_tree;
        for key in path.iter().map(String::as_str).chain([function_name]) {
            node = match *node {
                Value::Object(ref fields) => match fields.get(&Value::from(key)) {
                    Some(child) => child,
                    None => break,
                },
                Value::Undefined => break,
                _ => return Ok(()),
            };
        }
        if matches!(*node, Value::Number(_)) {
            return Ok(());
        }
        self.add_rule_to_tree(path, function_name, rule_index)
    }

    /// Check for conflicts between rule tree and data
    /// Returns an error if any rule path conflicts with data paths
    pub fn check_rule_data_conflicts(&self, data: &Value) -> Result<(), crate::rvm::vm::VmError> {
        crate::utils::depth::check_value(&self.rule_tree, Self::MAX_PATH_DEPTH).map_err(
            |error| crate::rvm::vm::VmError::RuleDataConflict {
                message: error.to_string(),
                pc: 0,
            },
        )?;
        let actual_rule_tree = &self.rule_tree["data"];

        match *actual_rule_tree {
            Value::Undefined => return Ok(()),
            Value::Object(ref rule_obj) if rule_obj.is_empty() => return Ok(()),
            _ => {}
        }

        self.check_conflicts_recursive(actual_rule_tree, data, &mut Vec::new())
    }

    /// Functions are in the rule tree only to detect conflicts with base data,
    /// which is done when they are called or their path is read.
    pub(crate) fn is_function_leaf(&self, node: &Value) -> bool {
        self.function_leaf_index(node).is_some()
    }

    /// The rule index of a function leaf in the rule tree.
    pub(crate) fn function_leaf_index(&self, node: &Value) -> Option<usize> {
        match *node {
            Value::Number(ref index) => index
                .as_u64()
                .and_then(|index| usize::try_from(index).ok())
                .filter(|&index| {
                    self.rule_infos
                        .get(index)
                        .is_some_and(|rule| rule.function_info.is_some())
                }),
            _ => None,
        }
    }

    /// Paths below `data` of the functions in the rule tree, by rule index.
    pub(crate) fn function_paths(&self) -> BTreeMap<usize, Vec<Value>> {
        let mut paths = BTreeMap::new();
        let mut pending = alloc::vec![(&self.rule_tree["data"], Vec::new())];
        while let Some((node, path)) = pending.pop() {
            if let Some(index) = self.function_leaf_index(node) {
                paths.insert(index, path);
                continue;
            }
            match *node {
                Value::Object(ref children) if path.len() < Self::MAX_PATH_DEPTH => {
                    for (key, child) in children.iter() {
                        let mut child_path = path.clone();
                        child_path.push(key.clone());
                        pending.push((child, child_path));
                    }
                }
                _ => {}
            }
        }
        paths
    }

    /// Check base data against the path of a function that is being called.
    pub(crate) fn check_function_data_conflict(path: &[Value], data: &Value) -> Result<(), String> {
        let join = |keys: &[Value]| {
            keys.iter()
                .map(|key| match *key {
                    Value::String(ref s) => s.to_string(),
                    ref other => other.to_string(),
                })
                .collect::<Vec<_>>()
                .join(".")
        };
        let mut node = data;
        for (depth, key) in path.iter().enumerate() {
            node = &node[key];
            if *node == Value::Undefined {
                return Ok(());
            }
            let prefix = path.get(..=depth).unwrap_or_default();
            if prefix.len() == path.len() {
                return Err(format!(
                    "Conflict: rule defines path '{}' but data also provides this path",
                    join(path)
                ));
            }
            if !matches!(*node, Value::Object(_)) {
                return Err(format!(
                    "Conflict: rule defines subpaths under '{}' but data provides a non-object value at this path",
                    join(prefix)
                ));
            }
        }
        Ok(())
    }

    /// Packages without rules leave empty objects in the rule tree; base data
    /// that is not an object takes precedence over them.
    fn contains_rule(&self, node: &Value) -> bool {
        match *node {
            Value::Number(_) => !self.is_function_leaf(node),
            Value::Object(ref obj) => obj.values().any(|child| self.contains_rule(child)),
            _ => false,
        }
    }

    fn check_conflicts_recursive(
        &self,
        rule_tree: &Value,
        data: &Value,
        current_path: &mut Vec<String>,
    ) -> Result<(), crate::rvm::vm::VmError> {
        match *rule_tree {
            Value::Object(ref rule_obj) => {
                for (key, rule_value) in rule_obj.iter() {
                    if let Value::String(ref key_str) = *key {
                        current_path.push(key_str.to_string());

                        let data_value = &data[key];

                        match *rule_value {
                            Value::Number(_) if self.is_function_leaf(rule_value) => {}
                            Value::Number(_) => {
                                if data_value != &Value::Undefined {
                                    return Err(crate::rvm::vm::VmError::RuleDataConflict {
                                        message: format!(
                                            "Conflict: rule defines path '{}' but data also provides this path",
                                            current_path.join("."),
                                        ),
                                        pc: 0,
                                    });
                                }
                            }
                            Value::Object(_) => {
                                if let Value::Object(_) = *data_value {
                                    self.check_conflicts_recursive(
                                        rule_value,
                                        data_value,
                                        current_path,
                                    )?;
                                } else if data_value != &Value::Undefined
                                    && self.contains_rule(rule_value)
                                {
                                    return Err(crate::rvm::vm::VmError::RuleDataConflict {
                                        message: format!(
                                            "Conflict: rule defines subpaths under '{}' but data provides a non-object value at this path",
                                            current_path.join("."),
                                        ),
                                        pc: 0,
                                    });
                                }
                            }
                            _ => {
                                return Err(crate::rvm::vm::VmError::RuleDataConflict {
                                    message: format!(
                                        "Invalid rule tree structure at path '{}'",
                                        current_path.join("."),
                                    ),
                                    pc: 0,
                                });
                            }
                        }

                        current_path.pop();
                    }
                }
            }
            _ => {
                return Err(crate::rvm::vm::VmError::RuleDataConflict {
                    message: "Rule tree root must be an object".to_string(),
                    pc: 0,
                });
            }
        }

        Ok(())
    }
}

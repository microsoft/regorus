// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![cfg(all(feature = "regex", feature = "rvm"))]

use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::vm::{ExecutionMode, RegoVM};
use regorus::utils::limits::ExecutionTimerConfig;
use regorus::{Engine, Rc, Value};
use std::num::NonZeroU32;
use std::time::Duration;

fn assert_limit_is_fatal(a: &str, b: &str, message: &str) {
    let input = Value::from_json_str(&serde_json::json!({"a": a, "b": b}).to_string()).unwrap();
    let policy =
        "package test\nimport rego.v1\np := true if { not regex.globs_match(input.a, input.b) }";
    for strict in [false, true] {
        let mut engine = Engine::new();
        engine
            .add_policy("glob.rego".into(), policy.into())
            .unwrap();
        engine.set_input(input.clone());
        engine.set_strict_builtin_errors(strict);
        let result = engine.eval_rule("data.test.p".into());
        assert!(
            result
                .as_ref()
                .err()
                .is_some_and(|e| e.to_string().contains(message)),
            "interpreter strict={strict}: {result:?}"
        );

        let compiled = engine
            .compile_with_entrypoint(&Rc::from("data.test.p"))
            .unwrap();
        let program = Compiler::compile_from_policy(&compiled, &["data.test.p"]).unwrap();
        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            let mut vm = RegoVM::new();
            vm.load_program(program.clone());
            vm.set_execution_mode(mode);
            vm.set_input(input.clone());
            vm.set_strict_builtin_errors(strict);
            let result = vm.execute_entry_point_by_name("data.test.p");
            assert!(
                result
                    .as_ref()
                    .err()
                    .is_some_and(|e| e.to_string().contains(message)),
                "VM {mode:?} strict={strict}: {result:?}"
            );
        }
    }
}

#[test]
fn token_limit_is_fatal_under_negation() {
    let glob = "a".repeat(257);
    assert_limit_is_fatal(&glob, &glob, "at most 256 tokens");
}

#[test]
fn work_limit_is_fatal_under_negation() {
    assert_limit_is_fatal(
        "aaa+.+..*[ab]*[ab].+a+b+.*b*b[ab]+[ab]*.*[ab]*a*b+a+a*.b+",
        "[ab]+[ab][ab]b*[ab]*a*b*b*a*a+b*[ab].a*..b+[ab][ab]*b*[ab]+[ab][ab]+a+",
        "too complex to compare",
    );
}

#[test]
fn resumed_glob_limit_clears_suspendable_vm_state() {
    use regorus::rvm::vm::ExecutionState;

    let input =
        Value::from_json_str(&serde_json::json!({"a": "a".repeat(257), "b": "b"}).to_string())
            .unwrap();
    let mut engine = Engine::new();
    engine
        .add_policy(
            "glob.rego".into(),
            "package test\nimport rego.v1\np := true if { not regex.globs_match(input.a, input.b) }".into(),
        )
        .unwrap();
    let compiled = engine
        .compile_with_entrypoint(&Rc::from("data.test.p"))
        .unwrap();
    let program = Compiler::compile_from_policy(&compiled, &["data.test.p"]).unwrap();
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.set_input(input);
    vm.set_step_mode(true);
    vm.execute_entry_point_by_name("data.test.p").unwrap();
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));
    vm.set_step_mode(false);
    let error = vm.resume(None).unwrap_err();
    assert!(error.to_string().contains("at most 256 tokens"));
    assert!(matches!(vm.execution_state(), ExecutionState::Error { .. }));
    assert!(vm.get_registers().is_empty());
    assert!(vm.get_call_stack().is_empty());
}

fn deadline_is_fatal_during_glob_search_under_negation(mode: Option<ExecutionMode>) {
    let input = Value::from_json_str(
        &serde_json::json!({
            "a": "aaa+.+..*[ab]*[ab].+a+b+.*b*b[ab]+[ab]*.*[ab]*a*b+a+a*.b+",
            "b": "[ab]+[ab][ab]b*[ab]*a*b*b*a*a+b*[ab].a*..b+[ab][ab]*b*[ab]+[ab][ab]+a+"
        })
        .to_string(),
    )
    .unwrap();
    let policy =
        "package test\nimport rego.v1\np := true if { not regex.globs_match(input.a, input.b) }";
    let mut engine = Engine::new();
    engine
        .add_policy("glob.rego".into(), policy.into())
        .unwrap();
    engine.set_input(input.clone());
    let compiled = engine
        .compile_with_entrypoint(&Rc::from("data.test.p"))
        .unwrap();
    let program = Compiler::compile_from_policy(&compiled, &["data.test.p"]).unwrap();
    let timer = ExecutionTimerConfig {
        limit: Duration::from_nanos(1),
        check_interval: NonZeroU32::new(1024).unwrap(),
    };
    if let Some(mode) = mode {
        let mut vm = RegoVM::new();
        vm.load_program(program);
        vm.set_execution_mode(mode);
        vm.set_input(input);
        vm.set_execution_timer_config(Some(timer));
        let result = vm.execute_entry_point_by_name("data.test.p");
        assert!(
            matches!(
                result,
                Err(regorus::rvm::vm::VmError::TimeLimitExceeded { .. })
            ),
            "VM {mode:?}: {result:?}"
        );
    } else {
        engine.set_execution_timer_config(timer);
        let result = engine.eval_rule("data.test.p".into());
        assert!(
            result
                .as_ref()
                .err()
                .is_some_and(|e| e.to_string().contains("execution exceeded time limit")),
            "interpreter: {result:?}"
        );
    }
}

#[test]
fn deadline_glob_interpreter() {
    deadline_is_fatal_during_glob_search_under_negation(None);
}

#[test]
fn deadline_glob_vm_run_to_completion() {
    deadline_is_fatal_during_glob_search_under_negation(Some(ExecutionMode::RunToCompletion));
}

#[test]
fn deadline_glob_vm_suspendable() {
    deadline_is_fatal_during_glob_search_under_negation(Some(ExecutionMode::Suspendable));
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
#[test]
fn class_parsing_obeys_vm_memory_budget() {
    use core::num::NonZeroU64;
    use regorus::MemoryBudgetConfig;
    let input = Value::from_json_str(
        &serde_json::json!({
            "a": format!("[{}]", "a".repeat(32_768)),
            "b": "a"
        })
        .to_string(),
    )
    .unwrap();
    let mut engine = Engine::new();
    engine.add_policy("glob.rego".into(), "package test\nimport rego.v1\np := true if { not regex.globs_match(input.a, input.b) }".into()).unwrap();
    engine.set_input(input.clone());
    let compiled = engine
        .compile_with_entrypoint(&Rc::from("data.test.p"))
        .unwrap();
    let program = Compiler::compile_from_policy(&compiled, &["data.test.p"]).unwrap();
    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for strict in [false, true] {
            let mut vm = RegoVM::new();
            vm.load_program(program.clone());
            vm.set_execution_mode(mode);
            vm.set_input(input.clone());
            vm.set_strict_builtin_errors(strict);
            vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                limit: NonZeroU64::new(64 * 1024).unwrap(),
            }));
            let result = vm.execute_entry_point_by_name("data.test.p");
            assert!(
                matches!(
                    result,
                    Err(regorus::rvm::vm::VmError::MemoryBudgetExceeded { .. })
                ),
                "{mode:?} strict={strict}: {result:?}"
            );
        }
    }
}

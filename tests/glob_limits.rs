// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![cfg(all(feature = "regex", feature = "rvm"))]

use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::vm::{ExecutionMode, RegoVM};
use regorus::{Engine, Rc, Value};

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

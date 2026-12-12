// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![cfg(feature = "rvm")]

use regorus::languages::rego::compiler::{Compiler, CompilerError, SpannedCompilerError};
use regorus::rvm::instructions::GuardMode;
use regorus::rvm::program::DeserializationResult;
use regorus::rvm::vm::{ExecutionMode, ExecutionState, RegoVM, SuspendReason, VmError};
use regorus::rvm::Instruction;
use regorus::rvm::{BuiltinPolicy, BuiltinPolicyError, Program};
use regorus::{Engine, Rc, Value};
use std::collections::BTreeSet;

/// Compile a single-rule Rego module and return the program.
fn compile_rule(module: &str) -> std::sync::Arc<regorus::rvm::program::Program> {
    let mut engine = Engine::new();
    engine
        .add_policy("test.rego".to_string(), module.to_string())
        .expect("failed to add policy");
    let compiled = engine
        .compile_with_entrypoint(&Rc::from("data.test.p"))
        .expect("failed to compile policy");
    Compiler::compile_from_policy(&compiled, &["data.test.p"]).expect("failed to compile to RVM")
}

fn compile_rule_with_host_await(
    module: &str,
    host_await_builtins: &[(&str, usize)],
) -> anyhow::Result<std::sync::Arc<Program>> {
    let mut engine = Engine::new();
    engine.add_policy("test.rego".to_string(), module.to_string())?;
    let compiled = engine.compile_with_entrypoint(&Rc::from("data.test.p"))?;
    Ok(Compiler::compile_from_policy_with_host_await(
        &compiled,
        &["data.test.p"],
        host_await_builtins,
    )?)
}

/// Assert that the program's instruction stream contains no collection-create
/// instructions (ArrayCreate, SetCreate, ObjectCreate), meaning the collections
/// were hoisted into the literal table.
fn assert_no_collection_create(program: &regorus::rvm::program::Program) {
    for (pc, instr) in program.instructions.iter().enumerate() {
        match instr {
            Instruction::ArrayCreate { .. } => {
                panic!("unexpected ArrayCreate at pc={pc}; expected hoisted constant")
            }
            Instruction::SetCreate { .. } => {
                panic!("unexpected SetCreate at pc={pc}; expected hoisted constant")
            }
            Instruction::ObjectCreate { .. } => {
                panic!("unexpected ObjectCreate at pc={pc}; expected hoisted constant")
            }
            _ => {}
        }
    }
}

/// Assert the literal table contains a value equal to `expected`.
fn assert_literal_exists(program: &regorus::rvm::program::Program, expected: &Value) {
    assert!(
        program.literals.iter().any(|v| v == expected),
        "expected literal {:?} not found in literal table: {:?}",
        expected,
        program.literals
    );
}

#[test]
fn rule_data_conflict_preserves_error_identity_and_pc() {
    let program = compile_rule(
        r#"
        package test
        p := 1
    "#,
    );
    let mut vm = RegoVM::new();
    vm.load_program(program);

    let error = vm
        .set_data(Value::from_json_str(r#"{"test":{"p":2}}"#).unwrap())
        .unwrap_err();
    assert!(matches!(
        error,
        VmError::RuleDataConflict { ref message, pc: 0 }
            if message.contains("rule defines path 'test.p'")
    ));
}

fn run_rvm_policy(module: &str, input: &str) -> anyhow::Result<Value> {
    let program = compile_rule(module);
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_input(Value::from_json_str(input)?);
    Ok(vm.execute_entry_point_by_name("data.test.p")?)
}

fn run_interpreter_policy(module: &str, input: &str) -> anyhow::Result<Value> {
    let mut engine = Engine::new();
    engine.add_policy("test.rego".to_string(), module.to_string())?;
    engine.set_input(Value::from_json_str(input)?);
    engine.eval_rule("data.test.p".to_string())
}

#[test]
fn complete_rule_conflict_is_undefined_in_rvm_and_interpreter() {
    let module = r#"
        package test
        p := input.left if input.enabled
        p := input.right if input.enabled
    "#;

    let conflict_input = r#"{"enabled":true,"left":1,"right":2}"#;
    assert_eq!(
        run_rvm_policy(module, conflict_input).unwrap(),
        Value::Undefined
    );
    let interpreter_error = run_interpreter_policy(module, conflict_input)
        .unwrap_err()
        .to_string();
    assert!(
        interpreter_error.contains("rule conflicts"),
        "unexpected interpreter error: {interpreter_error}"
    );

    let equal_input = r#"{"enabled":true,"left":1,"right":1}"#;
    assert_eq!(run_rvm_policy(module, equal_input).unwrap(), Value::from(1));
    assert_eq!(
        run_interpreter_policy(module, equal_input).unwrap(),
        Value::from(1)
    );
}

#[test]
fn function_rule_conflict_is_undefined_in_rvm_and_interpreter() {
    let module = r#"
        package test
        f(x) := input.left if input.enabled
        f(x) := input.right if input.enabled
        p := f(1)
    "#;

    let conflict_input = r#"{"enabled":true,"left":1,"right":2}"#;
    assert_eq!(
        run_rvm_policy(module, conflict_input).unwrap(),
        Value::Undefined
    );
    let interpreter_error = run_interpreter_policy(module, conflict_input)
        .unwrap_err()
        .to_string();
    assert!(
        interpreter_error.contains("functions must not produce multiple outputs"),
        "unexpected interpreter error: {interpreter_error}"
    );

    let equal_input = r#"{"enabled":true,"left":1,"right":1}"#;
    assert_eq!(run_rvm_policy(module, equal_input).unwrap(), Value::from(1));
    assert_eq!(
        run_interpreter_policy(module, equal_input).unwrap(),
        Value::from(1)
    );
}

#[test]
fn constant_array_is_hoisted() {
    let program = compile_rule(
        r#"
        package test
        p := x if { x := [1, 2, 3] }
    "#,
    );
    assert_no_collection_create(&program);
    assert_literal_exists(&program, &Value::from_json_str("[1, 2, 3]").unwrap());
}

#[test]
fn constant_set_is_hoisted() {
    let program = compile_rule(
        r#"
        package test
        p := x if { x := {1, 2, 3} }
    "#,
    );
    assert_no_collection_create(&program);
    let expected_set = Value::from(
        [1, 2, 3]
            .into_iter()
            .map(Value::from)
            .collect::<BTreeSet<_>>(),
    );
    assert_literal_exists(&program, &expected_set);
}

#[test]
fn constant_object_is_hoisted() {
    let program = compile_rule(
        r#"
        package test
        p := x if { x := {"a": 1, "b": 2} }
    "#,
    );
    assert_no_collection_create(&program);
    assert_literal_exists(
        &program,
        &Value::from_json_str(r#"{"a": 1, "b": 2}"#).unwrap(),
    );
}

#[test]
fn nested_constant_collection_is_hoisted() {
    let program = compile_rule(
        r#"
        package test
        p := x if { x := [1, [2, 3], {"k": "v"}] }
    "#,
    );
    assert_no_collection_create(&program);
    assert_literal_exists(
        &program,
        &Value::from_json_str(r#"[1, [2, 3], {"k": "v"}]"#).unwrap(),
    );
}

#[test]
fn unary_constants_preserve_arithmetic_negation_after_json_round_trip() -> anyhow::Result<()> {
    let module = r#"
        package test
        p if {
            [-(1), -(0), -(2)] == [-1, 0, -2]
            [-(1.5)] == [-1.5]
            [-(18446744073709551616)] == [-18446744073709551616]
            [{"n": -(3)}, [-(2)]] == [{"n": -3}, [-2]]
            {-(1), -(0)} == {-1, 0}
            {-(1): -(2)} == {-1: -2}
        }
    "#;
    let interpreter = run_interpreter_policy(module, "{}")?;
    assert_eq!(interpreter, Value::Bool(true));

    let program = compile_rule(module);
    let json = program.serialize_json().map_err(anyhow::Error::msg)?;
    let json_program =
        std::sync::Arc::new(Program::deserialize_json(&json).map_err(anyhow::Error::msg)?);
    for (snapshot, program) in [("native", program), ("json", json_program)] {
        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            for strict in [false, true] {
                let mut vm = RegoVM::new();
                vm.load_program(program.clone());
                vm.set_execution_mode(mode);
                vm.set_strict_builtin_errors(strict);
                assert_eq!(
                    vm.execute_entry_point_by_name("data.test.p")?,
                    interpreter,
                    "{snapshot}, {mode:?}, strict={strict}"
                );
            }
        }
    }

    Ok(())
}

#[test]
fn unary_rule_values_disable_early_exit_on_conflict() {
    let module = r#"
        package test
        p := -(1) if input.a
        p := -2 if input.b
    "#;
    let program = compile_rule(module);
    let rule = program
        .rule_infos
        .iter()
        .find(|rule| rule.name == "data.test.p")
        .expect("missing compiled rule");
    assert!(!rule.early_exit_on_first_success);

    let interpreter_error = run_interpreter_policy(module, r#"{"a":true,"b":true}"#)
        .expect_err("different unary rule values should conflict");
    assert!(
        interpreter_error.to_string().contains("rule conflicts"),
        "unexpected interpreter error: {interpreter_error}"
    );
}

#[test]
fn non_constant_array_is_not_hoisted() {
    let program = compile_rule(
        r#"
        package test
        p := x if { y := 1; x := [y, 2, 3] }
    "#,
    );
    // This array contains a variable reference, so it must NOT be hoisted.
    let has_array_create = program
        .instructions
        .iter()
        .any(|i| matches!(i, Instruction::ArrayCreate { .. }));
    assert!(
        has_array_create,
        "non-constant array should use ArrayCreate"
    );
}

// --- Eq + Guard(Condition) tests ---
//
// The compiler emits `Eq { dest, left, right }` followed by
// `Guard { register: dest, mode: Condition }` for equality checks,
// rather than a fused `AssertEq`.

/// Count occurrences of a specific instruction pattern in the program.
fn count_instructions(
    program: &regorus::rvm::program::Program,
    pred: impl Fn(&Instruction) -> bool,
) -> usize {
    program.instructions.iter().filter(|i| pred(i)).count()
}

/// Helper: check that the program contains an Eq followed by Guard(Condition).
fn has_eq_guard_condition(program: &regorus::rvm::program::Program) -> bool {
    program.instructions.windows(2).any(|w| {
        matches!(w[0], Instruction::Eq { .. })
            && matches!(
                w[1],
                Instruction::Guard {
                    mode: GuardMode::Condition,
                    ..
                }
            )
    })
}

#[test]
fn equality_check_emits_eq_guard() {
    // Assignment `x = 1` followed by `x = 1` triggers Eq + Guard(Condition).
    let program = compile_rule(
        r#"
        package test
        p if { x = 1; x = 1 }
    "#,
    );
    assert!(
        has_eq_guard_condition(&program),
        "expected Eq + Guard(Condition) pair for equality check"
    );
}

#[test]
fn destructuring_equality_emits_eq_guard() {
    let program = compile_rule(
        r#"
        package test
        p if { [1, x] := [1, 2] }
    "#,
    );
    assert!(
        has_eq_guard_condition(&program),
        "expected Eq + Guard(Condition) for destructuring equality"
    );
}

#[test]
fn not_expr_emits_not_plus_guard_condition() {
    let program = compile_rule(
        r#"
        package test
        p if { not false }
    "#,
    );
    // The compiler emits Not { dest, operand } + Guard { register: dest, mode: Condition }.
    let not_count = count_instructions(&program, |i| matches!(i, Instruction::Not { .. }));
    assert!(
        not_count > 0,
        "expected Not instruction for `not` expression"
    );
    let guard_cond_count = count_instructions(&program, |i| {
        matches!(
            i,
            Instruction::Guard {
                mode: GuardMode::Condition,
                ..
            }
        )
    });
    assert!(
        guard_cond_count > 0,
        "expected Guard(Condition) after Not instruction"
    );
}

// --- B-11: early_exit_on_first_success flag tests ---

/// Find a RuleInfo by name suffix (e.g., "check" matches "data.test.check").
fn find_rule_info<'a>(
    program: &'a regorus::rvm::program::Program,
    name_suffix: &str,
) -> &'a regorus::rvm::program::RuleInfo {
    program
        .rule_infos
        .iter()
        .find(|ri| ri.name.ends_with(name_suffix))
        .unwrap_or_else(|| panic!("no RuleInfo ending with '{name_suffix}'"))
}

#[test]
fn early_exit_set_for_implicit_true_multi_def() {
    let program = compile_rule(
        r#"
        package test
        p if { 1 == 1 }
        p if { 2 == 2 }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        ri.early_exit_on_first_success,
        "two implicit-true defs should set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_set_for_same_literal_string() {
    let program = compile_rule(
        r#"
        package test
        p := "ok" if { 1 == 1 }
        p := "ok" if { 2 == 2 }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        ri.early_exit_on_first_success,
        "two defs both returning \"ok\" should set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_not_set_for_different_literals() {
    let program = compile_rule(
        r#"
        package test
        p := "a" if { 1 == 1 }
        p := "b" if { 2 == 2 }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        !ri.early_exit_on_first_success,
        "defs returning different literals must NOT set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_not_set_for_computed_values() {
    let program = compile_rule(
        r#"
        package test
        p := x if { x := 1 + 1 }
        p := x if { x := 2 + 0 }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        !ri.early_exit_on_first_success,
        "computed expressions must NOT set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_not_set_for_single_definition() {
    let program = compile_rule(
        r#"
        package test
        p if { 1 == 1 }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        !ri.early_exit_on_first_success,
        "single definition should not set early_exit (only ≥2 defs)"
    );
}

#[test]
fn early_exit_not_set_for_else_with_different_values() {
    let program = compile_rule(
        r#"
        package test
        p := "a" if { false } else := "b" if { true }
        p := "a" if { true }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        !ri.early_exit_on_first_success,
        "else branches with different values must NOT set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_set_for_else_with_same_values() {
    let program = compile_rule(
        r#"
        package test
        p := "x" if { false } else := "x" if { true }
        p := "x" if { true }
    "#,
    );
    let ri = find_rule_info(&program, ".p");
    assert!(
        ri.early_exit_on_first_success,
        "else branches all returning same literal should set early_exit_on_first_success"
    );
}

#[test]
fn early_exit_set_for_implicit_true_function() {
    let mut engine = Engine::new();
    engine
        .add_policy(
            "test.rego".to_string(),
            r#"
            package test
            check(x) if { x > 0 }
            check(x) if { x < -10 }
            p := check(5)
        "#
            .to_string(),
        )
        .expect("failed to add policy");
    let compiled = engine
        .compile_with_entrypoint(&Rc::from("data.test.p"))
        .expect("failed to compile");
    let program = Compiler::compile_from_policy(&compiled, &["data.test.p"])
        .expect("failed to compile to RVM");
    let ri = find_rule_info(&program, ".check");
    assert!(
        ri.early_exit_on_first_success,
        "implicit-true function with 2 defs should set early_exit_on_first_success"
    );
}

fn compile_modules_with_host_await(
    modules: &[(&str, &str)],
    entry_points: &[&str],
    host_await_builtins: &[(&str, usize)],
) -> anyhow::Result<std::sync::Arc<Program>> {
    let mut engine = Engine::new();
    for (id, content) in modules {
        engine.add_policy((*id).to_string(), (*content).to_string())?;
    }
    let entry_point = *entry_points.first().expect("at least one entry point");
    let compiled = engine.compile_with_entrypoint(&Rc::from(entry_point))?;
    Ok(Compiler::compile_from_policy_with_host_await(
        &compiled,
        entry_points,
        host_await_builtins,
    )?)
}

fn has_registered_host_await(program: &Program, identifier: &str) -> bool {
    program.instructions.windows(2).any(|instructions| {
        let [Instruction::Load { dest, literal_idx }, Instruction::HostAwait { id, .. }] =
            instructions
        else {
            return false;
        };

        dest == id
            && matches!(
                program.literals.get(usize::from(*literal_idx)),
                Some(Value::String(literal)) if literal.as_ref() == identifier
            )
    })
}

fn assert_program_validation_rejects_emitted_builtin(builtin: &str, expression: &str) {
    let module = format!("package test\np := {expression}");
    let program = compile_rule(&module);
    assert!(matches!(
        program.validate_builtin_policy(&builtin_policy(&[builtin])),
        Err(BuiltinPolicyError::BuiltinDisabled { name }) if name == builtin
    ));
}

fn builtin_policy(names: &[&str]) -> BuiltinPolicy {
    BuiltinPolicy::from_disabled_names(names).expect("builtin names are registered")
}

#[test]
fn builtin_policy_validates_exact_registered_names_and_normalizes_duplicates() {
    let policy = builtin_policy(&["count", "count"]);
    assert_eq!(policy.disabled_names(), ["count"]);
    assert!(BuiltinPolicy::default().disabled_names().is_empty());
    assert!(matches!(
        BuiltinPolicy::from_disabled_names(&["not_a_registered_builtin"]),
        Err(BuiltinPolicyError::UnknownBuiltin { name })
            if name == "not_a_registered_builtin"
    ));
    assert!(matches!(
        BuiltinPolicy::from_disabled_names(&["count..nested"]),
        Err(BuiltinPolicyError::InvalidName { name }) if name == "count..nested"
    ));
    assert!(matches!(
        BuiltinPolicy::from_disabled_names(&[" count"]),
        Err(BuiltinPolicyError::InvalidName { name }) if name == " count"
    ));
    assert!(matches!(
        BuiltinPolicy::from_disabled_names(&["Count"]),
        Err(BuiltinPolicyError::UnknownBuiltin { name }) if name == "Count"
    ));
}

#[test]
fn program_validation_rejects_emitted_native_builtin_without_mutating_program() {
    let program = compile_rule("package test\np := count([])");
    let serialized = program.serialize_binary().expect("serialize program");
    let policy = builtin_policy(&["count"]);

    assert!(matches!(
        program.validate_builtin_policy(&policy),
        Err(BuiltinPolicyError::BuiltinDisabled { name }) if name == "count"
    ));
    program
        .validate_builtin_policy(&BuiltinPolicy::default())
        .expect("an empty policy allows the program");
    assert_eq!(
        program
            .serialize_binary()
            .expect("serialize unchanged program"),
        serialized,
        "validation must not persist policy state on Program"
    );

    let shared = program.clone();
    assert!(matches!(
        shared.validate_builtin_policy(&policy),
        Err(BuiltinPolicyError::BuiltinDisabled { name }) if name == "count"
    ));
    assert_eq!(
        program
            .serialize_binary()
            .expect("serialize shared program"),
        serialized,
        "validating a shared Program must not mutate it"
    );

    let round_tripped =
        match Program::deserialize_binary(&serialized).expect("deserialize program v6") {
            regorus::rvm::program::DeserializationResult::Complete(program) => program,
            regorus::rvm::program::DeserializationResult::Partial(_) => {
                panic!("program v6 should deserialize completely")
            }
        };
    assert!(matches!(
        round_tripped.validate_builtin_policy(&policy),
        Err(BuiltinPolicyError::BuiltinDisabled { name }) if name == "count"
    ));
    round_tripped
        .validate_builtin_policy(&BuiltinPolicy::default())
        .expect("a round-tripped program has no installed policy");
    assert_eq!(
        round_tripped
            .serialize_binary()
            .expect("serialize round-tripped program"),
        serialized
    );
}

#[test]
fn program_validation_rejects_emitted_native_builtin_calls() {
    assert_program_validation_rejects_emitted_builtin("count", "count([])");
}

#[cfg(feature = "http")]
#[test]
fn program_validation_rejects_emitted_http_send() {
    assert_program_validation_rejects_emitted_builtin("http.send", "http.send({})");
}

#[cfg(feature = "uuid")]
#[test]
fn program_validation_rejects_emitted_uuid_rfc4122() {
    assert_program_validation_rejects_emitted_builtin("uuid.rfc4122", "uuid.rfc4122(\"v4\")");
}

#[cfg(feature = "rand")]
#[test]
fn program_validation_rejects_emitted_rand_intn() {
    assert_program_validation_rejects_emitted_builtin("rand.intn", "rand.intn(1, 2)");
}

#[cfg(feature = "time")]
#[test]
fn program_validation_rejects_emitted_time_now_ns() {
    assert_program_validation_rejects_emitted_builtin("time.now_ns", "time.now_ns()");
}

#[test]
fn program_validation_rejects_emitted_set_operators_in_rules_and_comprehensions() {
    let cases = [
        ("package test\np := {1} | {2}", "__builtin_sets.union"),
        (
            "package test\np := {1} & {2}",
            "__builtin_sets.intersection",
        ),
        (
            "package test\np := [result | result := ({1} | {2})]",
            "__builtin_sets.union",
        ),
        (
            "package test\np := [result | result := ({1} & {2})]",
            "__builtin_sets.intersection",
        ),
    ];

    for (module, builtin) in cases {
        let program = compile_rule(module);
        assert!(matches!(
            program.validate_builtin_policy(&builtin_policy(&[builtin])),
            Err(BuiltinPolicyError::BuiltinDisabled { name }) if name == builtin
        ));
    }
}

#[test]
fn program_validation_allows_unemitted_uses_in_unused_rules_and_defaults() {
    let program = compile_rule(
        r#"
package test
default p := count([])
p := true
unused := count([])
"#,
    );
    program
        .validate_builtin_policy(&builtin_policy(&["count"]))
        .expect("unemitted default and unused-rule calls are outside the emitted table");

    assert!(
        program.builtin_info_table.is_empty(),
        "unemitted source calls must not appear in Program builtin metadata"
    );
    let mut vm = RegoVM::new();
    vm.load_program(program);
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.p")
            .expect("the selected rule has no disabled builtin"),
        Value::Bool(true)
    );
}

#[test]
fn default_program_policy_allows_emitted_set_operators() {
    let program = compile_rule(
        r#"
package test
p := ({1} | {2}) == (({2, 3} & {4, 2}) | {1, 2})
"#,
    );
    let names = program
        .builtin_info_table
        .iter()
        .map(|info| info.name.as_str())
        .collect::<BTreeSet<_>>();
    assert!(names.contains("__builtin_sets.union"));
    assert!(names.contains("__builtin_sets.intersection"));

    let mut vm = RegoVM::new();
    vm.load_program(program);
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.p")
            .expect("default policy allows set operators"),
        Value::Bool(true)
    );
}

#[test]
fn program_validation_does_not_mistake_user_defined_or_imported_names_for_builtins() {
    let program = compile_modules_with_host_await(
        &[
            ("helpers.rego", "package helpers\ncount(_) := \"helper\""),
            (
                "test.rego",
                "package test\nimport data.helpers as h\ncount(_) := \"local\"\np := count([]) == h.count([])",
            ),
        ],
        &["data.test.p"],
        &[],
    )
    .expect("user-defined functions are not native builtin calls");
    program
        .validate_builtin_policy(&builtin_policy(&["count"]))
        .expect("user-defined and imported functions are not native builtin calls");
    assert!(
        program.builtin_info_table.is_empty(),
        "user-defined functions must not create native builtin metadata"
    );
    let mut vm = RegoVM::new();
    vm.load_program(program);
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.p")
            .expect("local user function remains allowed"),
        Value::Bool(false)
    );
}

#[test]
fn program_validation_does_not_mistake_unrelated_string_literals_for_builtins() {
    let program = compile_rule("package test\np := \"count\"");
    program
        .validate_builtin_policy(&builtin_policy(&["count"]))
        .expect("a string literal is not a native builtin call");
    assert!(program.builtin_info_table.is_empty());
}

#[test]
fn program_validation_admits_registered_count_and_runtime_denies_before_response_or_yield() {
    let policy = builtin_policy(&["count"]);
    let program =
        compile_rule_with_host_await("package test\np := count(input.value)", &[("count", 1)])
            .expect("native-table admission must not reject a registered host call");
    program
        .validate_builtin_policy(&policy)
        .expect("registered host calls are not native builtin table entries");
    assert!(
        program
            .builtin_info_table
            .iter()
            .all(|builtin| builtin.name != "count"),
        "registered host calls must not be classified as native builtins"
    );
    assert!(
        has_registered_host_await(&program, "count"),
        "the registered call must be emitted as a HostAwait instruction"
    );

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        let mut denied_vm = RegoVM::new();
        denied_vm.set_execution_mode(mode);
        denied_vm.load_program(program.clone());
        denied_vm
            .set_builtin_policy(policy.clone())
            .expect("the runtime policy can be applied before execution");
        denied_vm.set_input(Value::from_json_str(r#"{"value":1}"#).unwrap());
        denied_vm.set_host_await_responses([(Value::from("count"), [Value::from(42)])]);

        let error = denied_vm
            .execute_entry_point_by_name("data.test.p")
            .expect_err("a reached forbidden HostAwait must fail before response or yield");
        assert!(matches!(
            error,
            VmError::BuiltinDisabled { ref name, .. } if name == "count"
        ));
        assert!(matches!(
            denied_vm.execution_state(),
            ExecutionState::Error {
                error: VmError::BuiltinDisabled { name, .. }
            } if name == "count"
        ));
        assert!(
            denied_vm.suspend_reason().is_none(),
            "a forbidden HostAwait must not publish a suspension"
        );

        if mode == ExecutionMode::RunToCompletion {
            denied_vm
                .set_builtin_policy(BuiltinPolicy::default())
                .expect("a terminal error allows replacing the policy");
            assert_eq!(
                denied_vm
                    .execute_entry_point_by_name("data.test.p")
                    .expect("the denied call did not consume its queued response"),
                Value::from(42)
            );
        }

        let mut allowed_vm = RegoVM::new();
        allowed_vm.set_execution_mode(mode);
        allowed_vm.load_program(program.clone());
        allowed_vm
            .set_builtin_policy(BuiltinPolicy::default())
            .expect("an empty policy allows registered host calls");
        allowed_vm.set_input(Value::from_json_str(r#"{"value":1}"#).unwrap());
        allowed_vm.set_host_await_responses([(Value::from("count"), [Value::from(42)])]);

        match mode {
            ExecutionMode::RunToCompletion => assert_eq!(
                allowed_vm
                    .execute_entry_point_by_name("data.test.p")
                    .expect("an allowed registered host call consumes its response"),
                Value::from(42)
            ),
            ExecutionMode::Suspendable => {
                allowed_vm
                    .execute_entry_point_by_name("data.test.p")
                    .expect("an allowed registered host call suspends");
                assert!(matches!(
                    allowed_vm.suspend_reason(),
                    Some(SuspendReason::HostAwait {
                        identifier: Value::String(name),
                        ..
                    }) if name.as_ref() == "count"
                ));
                assert_eq!(
                    allowed_vm
                        .resume(Some(Value::from(42)))
                        .expect("the allowed host response completes execution"),
                    Value::from(42)
                );
            }
        }
    }
}

#[test]
fn program_validation_allows_emitted_but_unexecuted_registered_host_site() {
    let policy = builtin_policy(&["count"]);
    let program = compile_modules_with_host_await(
        &[(
            "test.rego",
            "package test\nallowed := true\nforbidden := count(input.value)",
        )],
        &["data.test.allowed", "data.test.forbidden"],
        &[("count", 1)],
    )
    .expect("both entry points compile with the registered host call");

    assert!(
        has_registered_host_await(&program, "count"),
        "the unexecuted forbidden rule must contain an emitted registered HostAwait"
    );
    assert!(
        program
            .builtin_info_table
            .iter()
            .all(|builtin| builtin.name != "count"),
        "registered host calls are not native builtin table entries"
    );
    program
        .validate_builtin_policy(&policy)
        .expect("an emitted but unexecuted host call is outside native-table validation");

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_builtin_policy(policy)
        .expect("the runtime policy can be applied before execution");
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.allowed")
            .expect("the allowed entry point does not reach the forbidden host site"),
        Value::Bool(true)
    );
}

#[test]
fn runtime_denies_registered_count_after_allowed_lookup_argument_suspension() {
    let policy = builtin_policy(&["count"]);
    let program = compile_rule_with_host_await(
        "package test\np := count(__builtin_host_await([], \"lookup\"))",
        &[("count", 1)],
    )
    .expect("the registered count call compiles with a host-await argument");
    assert!(has_registered_host_await(&program, "count"));
    assert!(program
        .builtin_info_table
        .iter()
        .all(|builtin| builtin.name != "count"));
    program
        .validate_builtin_policy(&policy)
        .expect("native-table validation does not inspect registered host calls");

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    vm.set_builtin_policy(policy)
        .expect("the runtime policy can be applied before execution");
    vm.set_host_await_responses([(Value::from("count"), [Value::from(42)])]);

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the earlier allowed lookup suspends before the registered count call");
    assert!(matches!(
        vm.suspend_reason(),
        Some(SuspendReason::HostAwait {
            identifier: Value::String(name),
            argument,
            ..
        }) if name.as_ref() == "lookup" && argument == &Value::new_array()
    ));

    let error = vm
        .resume(Some(Value::from(7)))
        .expect_err("the reached registered count call is denied after lookup resumes");
    assert!(matches!(
        error,
        VmError::BuiltinDisabled { name, .. } if name == "count"
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::BuiltinDisabled { name, .. }
        } if name == "count"
    ));
    assert!(
        vm.suspend_reason().is_none(),
        "the registered count denial replaces the earlier lookup suspension"
    );
}

#[test]
fn runtime_disabled_builtin_is_fatal_before_undefined_arguments() {
    let program = compile_rule("package test\np := count(input.missing)");
    let policy = builtin_policy(&["count"]);

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for strict in [false, true] {
            let mut vm = RegoVM::new();
            vm.set_execution_mode(mode);
            vm.set_strict_builtin_errors(strict);
            vm.load_program(program.clone());
            vm.set_input(Value::new_object());
            vm.set_builtin_policy(policy.clone())
                .expect("policy can be applied before execution");

            let error = vm
                .execute_entry_point_by_name("data.test.p")
                .expect_err("disabled builtin calls must fail even with undefined arguments");
            assert!(
                matches!(
                    error,
                    VmError::BuiltinDisabled { ref name, .. } if name == "count"
                ),
                "disabled builtin must remain a fatal policy error, got: {error}"
            );
        }
    }
}

#[test]
fn runtime_dynamic_host_identifier_is_checked_before_response_or_suspension() {
    let program =
        compile_rule("package test\np := __builtin_host_await(input.argument, input.identifier)");
    let policy = builtin_policy(&["count"]);

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        let mut vm = RegoVM::new();
        vm.set_execution_mode(mode);
        vm.load_program(program.clone());
        vm.set_input(Value::from_json_str(r#"{"identifier":"count"}"#).unwrap());
        vm.set_host_await_responses([(Value::from("count"), [Value::from(42)])]);
        vm.set_builtin_policy(policy.clone())
            .expect("policy can be applied before execution");

        let error = vm
            .execute_entry_point_by_name("data.test.p")
            .expect_err("disabled identifiers must fail before host handling");
        assert!(matches!(
            error,
            VmError::BuiltinDisabled { ref name, .. } if name == "count"
        ));
        assert!(matches!(
            vm.execution_state(),
            ExecutionState::Error {
                error: VmError::BuiltinDisabled { name, .. }
            } if name == "count"
        ));
    }
}

#[test]
fn runtime_disabled_native_builtin_after_resume_is_terminal_and_reusable() {
    let program = compile_rule(
        r#"package test
p := count(__builtin_host_await([], "lookup"))"#,
    );
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    vm.set_builtin_policy(builtin_policy(&["count"]))
        .expect("policy can be applied before execution");

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the initial host await should suspend");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("lookup")
    ));

    let error = vm.resume(Some(Value::new_array()));
    assert!(matches!(
        error,
        Err(VmError::BuiltinDisabled { ref name, .. }) if name == "count"
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::BuiltinDisabled { name, .. }
        } if name == "count"
    ));
    assert!(vm.suspend_reason().is_none());
    assert!(matches!(
        vm.resume(Some(Value::new_array())),
        Err(VmError::InvalidResumeState { .. })
    ));

    vm.set_builtin_policy(BuiltinPolicy::default())
        .expect("an empty policy should reset a terminal VM");
    assert!(matches!(vm.execution_state(), ExecutionState::Ready));

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the reused VM should suspend on the host await");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("lookup")
    ));
    assert_eq!(
        vm.resume(Some(Value::new_array()))
            .expect("the unrestricted builtin should run after reset"),
        Value::from(0)
    );
}

#[test]
fn runtime_disabled_dynamic_host_identifier_after_resume_is_terminal_and_reusable() {
    let program = compile_rule(
        r#"package test
p := __builtin_host_await([], __builtin_host_await([], "lookup"))"#,
    );
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    vm.set_host_await_responses([(Value::from("count"), [Value::from(42)])]);
    vm.set_builtin_policy(builtin_policy(&["count"]))
        .expect("policy can be applied before execution");

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the inner host await should suspend");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("lookup")
    ));

    let error = vm.resume(Some(Value::from("count")));
    assert!(matches!(
        error,
        Err(VmError::BuiltinDisabled { ref name, .. }) if name == "count"
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::BuiltinDisabled { name, .. }
        } if name == "count"
    ));
    assert!(vm.suspend_reason().is_none());
    assert!(matches!(
        vm.resume(Some(Value::from(42))),
        Err(VmError::InvalidResumeState { .. })
    ));

    vm.set_builtin_policy(BuiltinPolicy::default())
        .expect("an empty policy should reset a terminal VM");
    assert!(matches!(vm.execution_state(), ExecutionState::Ready));

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the reused VM should suspend on the inner host await");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("lookup")
    ));
    vm.resume(Some(Value::from("count")))
        .expect("the unrestricted outer host await should suspend");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("count")
    ));
    assert_eq!(
        vm.resume(Some(Value::from(42)))
            .expect("the reused VM should complete after the second host await"),
        Value::from(42)
    );
}

#[test]
fn missing_host_await_resume_value_preserves_suspension() {
    let program = compile_rule("package test\np := __builtin_host_await([], \"lookup\")");
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);

    vm.execute_entry_point_by_name("data.test.p")
        .expect("the host await should suspend");
    let error = vm
        .resume(None)
        .expect_err("a host await requires a resume value");
    assert!(matches!(error, VmError::MissingResumeValue { .. }));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { identifier, .. },
            ..
        } if identifier == &Value::from("lookup")
    ));
    assert_eq!(
        vm.resume(Some(Value::from(7)))
            .expect("the suspended VM should remain retryable"),
        Value::from(7)
    );
}

#[test]
fn runtime_host_only_identifier_is_not_restricted_as_a_native_builtin() {
    let program =
        compile_rule_with_host_await("package test\np := lookup(input.value)", &[("lookup", 1)])
            .expect("host-only identifiers are not native builtins");

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    vm.set_input(Value::from_json_str(r#"{"value":1}"#).unwrap());
    vm.set_builtin_policy(builtin_policy(&["count"]))
        .expect("policy can be applied before execution");
    vm.execute_entry_point_by_name("data.test.p")
        .expect("host-only HostAwait is not blocked");
    assert!(matches!(
        vm.suspend_reason(),
        Some(SuspendReason::HostAwait {
            identifier: Value::String(name),
            ..
        }) if name.as_ref() == "lookup"
    ));
}

#[test]
fn serialized_program_uses_independent_vm_builtin_policies() {
    let program = compile_rule("package test\np := count([])");
    let serialized = program
        .serialize_binary()
        .expect("serialize compiled program");
    let deserialized =
        match Program::deserialize_binary(&serialized).expect("deserialize compiled program") {
            regorus::rvm::program::DeserializationResult::Complete(program) => {
                std::sync::Arc::new(program)
            }
            regorus::rvm::program::DeserializationResult::Partial(_) => {
                panic!("compiled program should deserialize completely")
            }
        };

    let mut restricted = RegoVM::new();
    restricted.load_program(deserialized.clone());
    restricted
        .set_builtin_policy(builtin_policy(&["count"]))
        .expect("policy applies to one VM");
    assert!(matches!(
        restricted.execute_entry_point_by_name("data.test.p"),
        Err(VmError::BuiltinDisabled { name, .. }) if name == "count"
    ));

    let mut unrestricted = RegoVM::new();
    unrestricted.load_program(deserialized);
    assert_eq!(
        unrestricted
            .execute_entry_point_by_name("data.test.p")
            .expect("the shared serialized program is unrestricted in another VM"),
        Value::from(0)
    );
}

#[test]
fn builtin_policy_replacement_is_atomic_while_suspended_and_resets_after_error() {
    let host_program =
        compile_rule("package test\np := __builtin_host_await(input.argument, \"host\")");
    let mut suspended = RegoVM::new();
    suspended.set_execution_mode(ExecutionMode::Suspendable);
    suspended.load_program(host_program);
    suspended.set_input(Value::from_json_str(r#"{"argument":1}"#).unwrap());
    suspended
        .execute_entry_point_by_name("data.test.p")
        .expect("host call suspends");
    let error = suspended
        .set_builtin_policy(builtin_policy(&["count"]))
        .expect_err("policy changes are rejected while suspended");
    assert!(matches!(
        error,
        VmError::BuiltinPolicyChangeWhileExecuting { .. }
    ));
    assert!(suspended.get_builtin_policy().disabled_names().is_empty());
    assert!(matches!(
        suspended.execution_state(),
        ExecutionState::Suspended { .. }
    ));
    assert_eq!(
        suspended.resume(Some(Value::from(7))).unwrap(),
        Value::from(7)
    );

    let program = compile_rule("package test\np := count([])");
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_builtin_policy(builtin_policy(&["count"]))
        .expect("policy applies before execution");
    assert!(matches!(
        vm.execute_entry_point_by_name("data.test.p"),
        Err(VmError::BuiltinDisabled { name, .. }) if name == "count"
    ));
    vm.set_builtin_policy(BuiltinPolicy::default())
        .expect("terminal error state allows policy replacement");
    assert!(matches!(vm.execution_state(), ExecutionState::Ready));
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.p").unwrap(),
        Value::from(0)
    );
}

#[test]
fn numeric_overflow_is_fatal_in_all_vm_modes_and_strictness_settings() {
    let program = compile_rule(
        r#"package test
p contains "survives_only_if_overflow_is_absorbed" if { true }
p contains ((1e300 * 1e300) + 0.5) if { true }
"#,
    );

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for strict in [false, true] {
            let mut vm = RegoVM::new();
            vm.set_execution_mode(mode);
            vm.set_strict_builtin_errors(strict);
            vm.load_program(program.clone());

            let result = vm.execute_entry_point_by_name("data.test.p");
            assert!(
                matches!(
                    result,
                    Err(VmError::NumericOverflow {
                        operation: "addition",
                        ..
                    })
                ),
                "numeric overflow must remain fatal for {mode:?}, strict={strict}; got {result:?}"
            );
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::NumericOverflow {
                        operation: "addition",
                        ..
                    }
                }
            ));
            assert!(vm.suspend_reason().is_none());
        }
    }
}

#[test]
fn registered_host_await_compiles_zero_two_and_nine_inputs() {
    for (arg_count, call) in [
        (0, "lookup()"),
        (1, "lookup(\"ping\")"),
        (2, "lookup(1, 2)"),
        (9, "lookup(1, 2, 3, 4, 5, 6, 7, 8, 9)"),
    ] {
        let module = format!("package test\np := {call}");
        compile_rule_with_host_await(&module, &[("lookup", arg_count)])
            .unwrap_or_else(|error| panic!("failed to compile arity {arg_count}: {error}"));
    }
}

#[test]
fn registered_host_await_accepts_many_reused_input_registers() -> anyhow::Result<()> {
    const ARG_COUNT: usize = 253;
    let args = std::iter::repeat_n("input", ARG_COUNT)
        .collect::<Vec<_>>()
        .chunks(12)
        .map(|line| format!("  {}", line.join(", ")))
        .collect::<Vec<_>>()
        .join(",\n");
    let module = format!("package test\np := lookup(\n{args}\n)");
    let program = compile_rule_with_host_await(&module, &[("lookup", ARG_COUNT)])?;
    let input_json = r#"{"nested":[1,{"key":"value"}]}"#;
    let input = Value::from_json_str(input_json)?;
    let expected_payload = Value::from_json_str(&format!(
        "[{}]",
        std::iter::repeat_n(input_json, ARG_COUNT)
            .collect::<Vec<_>>()
            .join(",")
    ))?;

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    vm.set_input(input);
    vm.execute()?;

    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended {
            reason: SuspendReason::HostAwait { argument, .. },
            ..
        } if argument == &expected_payload
    ));
    vm.resume(Some(Value::from("host-response")))?;
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Completed { result } if result == &Value::from("host-response")
    ));
    Ok(())
}

#[test]
fn registered_host_await_round_trip_preserves_array_payload() {
    let cases = [
        (0, "", "[]"),
        (1, r#""ping""#, r#"["ping"]"#),
        (2, r#"5, {"nested": [1, 2]}"#, r#"[5, {"nested": [1, 2]}]"#),
    ];

    for (arg_count, args, expected_payload) in cases {
        let module = format!("package test\np := lookup({args})");
        let program = compile_rule_with_host_await(&module, &[("lookup", arg_count)])
            .unwrap_or_else(|error| panic!("failed to compile arity {arg_count}: {error}"));
        let serialized = program
            .serialize_binary()
            .expect("failed to serialize program");
        let deserialized = match Program::deserialize_binary(&serialized)
            .expect("failed to deserialize program")
        {
            DeserializationResult::Complete(program) => std::sync::Arc::new(program),
            DeserializationResult::Partial(_) => panic!("expected a complete program"),
        };
        let expected_payload =
            Value::from_json_str(expected_payload).expect("invalid expected payload");

        for program in [program, deserialized] {
            let mut vm = RegoVM::new();
            vm.set_execution_mode(ExecutionMode::Suspendable);
            vm.load_program(program);
            let _ = vm.execute().expect("failed to execute program");
            match vm.execution_state() {
                ExecutionState::Suspended {
                    reason:
                        SuspendReason::HostAwait {
                            identifier,
                            argument,
                            ..
                        },
                    ..
                } => {
                    assert_eq!(identifier, &Value::from("lookup"));
                    assert_eq!(argument, &expected_payload);
                }
                state => panic!("expected HostAwait suspension, got {state:?}"),
            }

            vm.resume(Some(Value::from("pong")))
                .expect("failed to resume HostAwait");
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Completed { result } if result == &Value::from("pong")
            ));
        }
    }
}

#[test]
fn registered_host_await_legacy_program_keeps_raw_payload() {
    // Captured before array packing at e39a1d16; SHA-256:
    // 43DFCEED1CFD2761D385F9CAE518CDCBB385F04FB3AA1ADC7DF312E7884DD547.
    let program = match Program::deserialize_binary(include_bytes!(
        "fixtures/host_await_registered_raw_e39a1d16.rvm"
    ))
    .expect("failed to deserialize baseline program")
    {
        DeserializationResult::Complete(program) => std::sync::Arc::new(program),
        DeserializationResult::Partial(_) => panic!("expected a complete baseline program"),
    };
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program);
    let _ = vm.execute().expect("failed to execute baseline program");

    match vm.execution_state() {
        ExecutionState::Suspended {
            reason:
                SuspendReason::HostAwait {
                    identifier,
                    argument,
                    ..
                },
            ..
        } => {
            assert_eq!(identifier, &Value::from("lookup"));
            assert_eq!(argument, &Value::from("legacy"));
        }
        state => panic!("expected raw-payload HostAwait suspension, got {state:?}"),
    }
}

#[test]
fn registered_host_await_rejects_wrong_arity_before_compiling_inputs() {
    for (arg_count, call, actual_count) in [
        (2, "lookup(undefined_variable)", 1),
        (
            2,
            "lookup(undefined_0, undefined_1, undefined_2, undefined_3)",
            4,
        ),
        (usize::MAX, "lookup(undefined_variable)", 1),
    ] {
        let error = compile_rule_with_host_await(
            &format!("package test\np := {call}"),
            &[("lookup", arg_count)],
        )
        .expect_err("mismatched registered arity should fail");
        assert!(
            error.to_string().contains(&format!(
                "expects {arg_count} input arguments, got {actual_count}"
            )),
            "expected arity error, got {error}"
        );
    }
}

#[test]
fn registered_host_await_rejects_duplicate_name_with_different_arities() {
    let error = compile_rule_with_host_await(
        "package test\np := lookup(input.value)",
        &[("lookup", 1), ("lookup", 2)],
    )
    .expect_err("duplicate registration with different arities should fail");

    assert!(
        error.to_string().contains("already registered"),
        "expected duplicate-registration error, got {error}"
    );
}

#[derive(Debug, PartialEq)]
enum StrictProbeOutcome {
    Value(Value),
    DivisionError,
}

fn observe_strict_probe(result: Result<Value, VmError>) -> StrictProbeOutcome {
    match result {
        Ok(value) => StrictProbeOutcome::Value(value),
        Err(VmError::InvalidDivision { .. }) => StrictProbeOutcome::DivisionError,
        Err(VmError::ArithmeticError { message, .. }) if message.contains("Cannot divide") => {
            StrictProbeOutcome::DivisionError
        }
        Err(error) => panic!("expected strict divide-by-zero outcome, got {error:?}"),
    }
}

#[test]
fn registered_host_await_output_guard_restores_input_cache_run_to_completion() -> anyhow::Result<()>
{
    check_registered_host_await_output_guard_cache("input", "data", ExecutionMode::RunToCompletion)
}

#[test]
fn registered_host_await_output_guard_restores_input_cache_suspendable() -> anyhow::Result<()> {
    check_registered_host_await_output_guard_cache("input", "data", ExecutionMode::Suspendable)
}

#[test]
fn registered_host_await_output_guard_restores_data_cache_run_to_completion() -> anyhow::Result<()>
{
    check_registered_host_await_output_guard_cache("data", "input", ExecutionMode::RunToCompletion)
}

#[test]
fn registered_host_await_output_guard_restores_data_cache_suspendable() -> anyhow::Result<()> {
    check_registered_host_await_output_guard_cache("data", "input", ExecutionMode::Suspendable)
}

fn check_registered_host_await_output_guard_cache(
    output_root: &str,
    argument_root: &str,
    mode: ExecutionMode,
) -> anyhow::Result<()> {
    let program = compile_rule_with_host_await(
        &format!(
            r#"
            package test
            import rego.v1
            default p := false
            p if {{
                not echo({argument_root}.missing, {output_root}.expected)
                not {output_root}.blocked
            }}
            "#
        ),
        &[("echo", 1)],
    )?;
    let mut vm = RegoVM::new();
    vm.set_execution_mode(mode);
    vm.load_program(program);

    for (arguments, blocked, response, expected) in [
        ("{}", true, None, false),
        ("{}", false, None, true),
        (r#"{"missing":"request"}"#, true, Some("ok"), false),
        (r#"{"missing":"request"}"#, true, Some("mismatch"), false),
        (r#"{"missing":"request"}"#, false, Some("ok"), false),
        (r#"{"missing":"request"}"#, false, Some("mismatch"), true),
        ("{}", true, None, false),
    ] {
        let output = Value::from_json_str(&format!(r#"{{"expected":"ok","blocked":{blocked}}}"#))?;
        let arguments = Value::from_json_str(arguments)?;
        let (input, data) = if output_root == "input" {
            (output, arguments)
        } else {
            (arguments, output)
        };
        vm.set_input(input);
        vm.set_data(data)?;
        vm.set_host_await_responses([(
            Value::from("echo"),
            response.map(Value::from).into_iter().collect::<Vec<_>>(),
        )]);

        let mut result = vm.execute_entry_point_by_index(0)?;
        if let (ExecutionMode::Suspendable, Some(response)) = (mode, response) {
            let payload = Value::from_json_str(r#"["request"]"#)?;
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Suspended {
                    reason: SuspendReason::HostAwait { argument, .. },
                    ..
                } if argument == &payload
            ));
            result = vm.resume(Some(Value::from(response)))?;
        }
        assert_eq!(
            result,
            Value::Bool(expected),
            "{output_root} cache in {mode:?}: blocked={blocked}, response={response:?}"
        );
        if matches!(mode, ExecutionMode::Suspendable) {
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Completed { result } if result == &Value::Bool(expected)
            ));
        }
    }

    Ok(())
}

#[test]
fn registered_host_await_strict_output_division_matches_explicit_control_in_both_modes(
) -> anyhow::Result<()> {
    let entry_points = ["data.demo.allow", "data.demo.next"];
    let mut engine = Engine::new();
    engine.add_policy(
        "test.rego".to_string(),
        r#"
        package demo
        import rego.v1
        default allow := false
        allow if { echo(1, 1 / input.zero) }
        next := echo("next")
        "#
        .to_string(),
    )?;
    let compiled = engine.compile_with_entrypoint(&Rc::from(entry_points[0]))?;
    let registered_program =
        Compiler::compile_from_policy_with_host_await(&compiled, &entry_points, &[("echo", 1)])?;

    let mut explicit_engine = Engine::new();
    explicit_engine.add_policy(
        "test.rego".to_string(),
        r#"
        package demo
        import rego.v1
        default allow := false
        allow if { __builtin_host_await([1], "echo", 1 / input.zero) }
        next := __builtin_host_await("next", "echo")
        "#
        .to_string(),
    )?;
    let explicit_compiled = explicit_engine.compile_with_entrypoint(&Rc::from(entry_points[0]))?;
    let explicit_program = Compiler::compile_from_policy(&explicit_compiled, &entry_points)?;

    let run = |program: std::sync::Arc<Program>,
               mode: ExecutionMode,
               registered: bool|
     -> anyhow::Result<(StrictProbeOutcome, StrictProbeOutcome)> {
        let is_run_to_completion = matches!(mode, ExecutionMode::RunToCompletion);
        let mut vm = RegoVM::new();
        vm.set_execution_mode(mode);
        vm.set_strict_builtin_errors(true);
        vm.load_program(program);
        vm.set_input(Value::from_json_str(r#"{"zero":0}"#)?);
        if is_run_to_completion {
            vm.set_host_await_responses([(
                Value::from("echo"),
                vec![
                    Value::from("first-response"),
                    Value::from("second-response"),
                ],
            )]);
        }

        let first_result = if is_run_to_completion {
            vm.execute_entry_point_by_index(0)
        } else {
            vm.execute_entry_point_by_index(0)?;
            let first_payload = Value::from_json_str("[1]")?;
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Suspended {
                    reason:
                        SuspendReason::HostAwait {
                            identifier,
                            argument,
                            ..
                        },
                    ..
                } if identifier == &Value::from("echo") && argument == &first_payload
            ));
            vm.resume(Some(Value::from("first-response")))
        };
        let first_outcome = observe_strict_probe(first_result);

        let second_result = if is_run_to_completion {
            vm.execute_entry_point_by_index(1)
        } else {
            vm.execute_entry_point_by_index(1)?;
            let second_payload = if registered {
                Value::from_json_str(r#"["next"]"#)?
            } else {
                Value::from("next")
            };
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Suspended {
                    reason:
                        SuspendReason::HostAwait {
                            identifier,
                            argument,
                            ..
                        },
                    ..
                } if identifier == &Value::from("echo") && argument == &second_payload
            ));
            vm.resume(Some(Value::from("second-response")))
        };

        Ok((first_outcome, observe_strict_probe(second_result)))
    };

    let mut division_program = Program::new();
    division_program
        .entry_points
        .insert("divide".to_string(), 0);
    division_program.dispatch_window_size = 3;
    division_program.max_rule_window_size = 3;
    division_program.literals = vec![Value::from(1_u64), Value::from(0_u64)];
    division_program.add_instruction(
        Instruction::Load {
            dest: 0,
            literal_idx: 0,
        },
        None,
    );
    division_program.add_instruction(
        Instruction::Load {
            dest: 1,
            literal_idx: 1,
        },
        None,
    );
    division_program.add_instruction(
        Instruction::Div {
            dest: 2,
            left: 0,
            right: 1,
        },
        None,
    );
    division_program.add_instruction(Instruction::Return { value: 2 }, None);
    let division_program = std::sync::Arc::new(division_program);

    let mut non_strict_vm = RegoVM::new();
    non_strict_vm.set_strict_builtin_errors(false);
    non_strict_vm.load_program(division_program.clone());
    assert_eq!(non_strict_vm.execute()?, Value::Undefined);

    let mut strict_vm = RegoVM::new();
    strict_vm.set_strict_builtin_errors(true);
    strict_vm.load_program(division_program);
    assert!(
        matches!(strict_vm.execute(), Err(VmError::InvalidDivision { .. })),
        "strict divide-by-zero control must produce InvalidDivision"
    );

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        let registered = run(registered_program.clone(), mode, true)?;
        let explicit = run(explicit_program.clone(), mode, false)?;
        assert_eq!(
            registered, explicit,
            "registered/explicit mismatch in {mode:?}"
        );
        assert_eq!(
            registered.0,
            StrictProbeOutcome::Value(Value::Bool(false)),
            "the default-false rule should absorb the output-expression failure"
        );
        assert_eq!(
            registered.1,
            StrictProbeOutcome::Value(Value::from("second-response")),
            "the following call must receive the next response"
        );
    }

    Ok(())
}

#[test]
fn registered_host_await_nested_arguments_report_register_overflow() {
    let nested_inputs = (0..40)
        .map(|_| "[1 + 2, 3 + 4, 5 + 6]")
        .collect::<Vec<_>>()
        .join(", ");
    let module = format!("package test\np := lookup({nested_inputs})");
    let error = compile_rule_with_host_await(&module, &[("lookup", 40)])
        .expect_err("nested inputs beyond the register window should fail compilation");
    assert!(
        error.to_string().contains("register"),
        "expected a register-capacity error, got {error}"
    );
}

#[test]
fn registered_host_await_uses_last_supported_register_window() {
    let compile_call = |arg_count: usize| {
        let args = std::iter::repeat_n("1", arg_count)
            .collect::<Vec<_>>()
            .join(", ");
        compile_rule_with_host_await(
            &format!("package test\np := lookup({args})"),
            &[("lookup", arg_count)],
        )
    };

    let mut last_supported = 0;
    let mut first_rejected = 253;
    while last_supported + 1 < first_rejected {
        let candidate = last_supported + (first_rejected - last_supported) / 2;
        if compile_call(candidate).is_ok() {
            last_supported = candidate;
        } else {
            first_rejected = candidate;
        }
    }

    let program = compile_call(last_supported)
        .expect("last supported registered HostAwait arity should compile");
    assert!(
        program.max_rule_window_size >= u8::MAX - 5,
        "expected a near-capacity program, got a {}-register window at arity {last_supported}",
        program.max_rule_window_size
    );

    let error = compile_call(first_rejected)
        .expect_err("first rejected registered HostAwait arity should fail");
    assert_eq!(first_rejected, last_supported + 1);
    match error
        .downcast_ref::<SpannedCompilerError>()
        .map(|error| &error.error)
    {
        Some(CompilerError::RegisterOverflow {
            current,
            additional,
        }) => {
            assert!(
                usize::from(*current) + *additional > usize::from(u8::MAX),
                "overflow error does not cross the register window: {current} + {additional}"
            );
        }
        other => panic!("expected structured register-overflow error, got {other:?}: {error}"),
    }
}

#[test]
fn spans_refer_to_their_own_source() -> anyhow::Result<()> {
    // The entry point is in the second module, so its spans are recorded
    // before any span of the first module.
    let mut engine = Engine::new();
    engine.add_policy(
        "lib.rego".to_string(),
        "package lib\nimport rego.v1\n\nadmin if input.role == \"admin\"\n".to_string(),
    )?;
    engine.add_policy(
        "main.rego".to_string(),
        "package main\nimport rego.v1\n\n\n\nallow if data.lib.admin\n".to_string(),
    )?;
    engine.add_policy(
        "unused.rego".to_string(),
        "package unused\n\nx := 1\n".to_string(),
    )?;
    let compiled = engine.compile_with_entrypoint(&Rc::from("data.main.allow"))?;
    let program = Compiler::compile_from_policy(&compiled, &["data.main.allow"])?;

    let mut names = BTreeSet::new();
    for span in program.instruction_spans.iter().flatten() {
        if span.line == 0 {
            continue;
        }
        let source = &program.sources[span.source_index];
        let line = source
            .content
            .lines()
            .nth(span.line - 1)
            .unwrap_or_default();
        match source.name.as_str() {
            "main.rego" => assert!(line.starts_with("allow"), "{line}"),
            "lib.rego" => assert!(line.starts_with("admin"), "{line}"),
            name => panic!("span in {name}"),
        }
        names.insert(source.name.as_str());
    }
    assert_eq!(names, BTreeSet::from(["lib.rego", "main.rego"]));
    assert_eq!(program.sources.len(), 3);
    Ok(())
}

#[test]
fn some_in_patterns_have_their_own_spans() -> anyhow::Result<()> {
    // The collections are on their own lines, so pattern spans can't be
    // confused with them.
    let array = "[x, 1]";
    let object = "{\"k\": y, \"n\": 1}";
    let key = "[k, 22]";
    let rego = format!(
        "package test\nimport rego.v1\n\np if {{\n  some {array} in\n    input.pairs\n  some {object} in\n    input.objects\n  some {key}, z in\n    input.keyed\n  x == y\n}}\n"
    );
    let mut engine = Engine::new();
    engine.add_policy("test.rego".to_string(), rego)?;
    let compiled = engine.compile_with_entrypoint(&Rc::from("data.test.p"))?;
    let program = Compiler::compile_from_policy(&compiled, &["data.test.p"])?;

    let spans: BTreeSet<_> = program
        .instruction_spans
        .iter()
        .flatten()
        .map(|span| (span.line, span.column, span.length))
        .collect();
    assert!(spans.contains(&(5, 8, array.len())), "{spans:?}");
    assert!(spans.contains(&(7, 8, object.len())), "{spans:?}");
    assert!(spans.contains(&(9, 8, key.len())), "{spans:?}");
    Ok(())
}

#[test]
fn modules_with_the_same_path_keep_their_own_source() -> anyhow::Result<()> {
    let mut engine = Engine::new();
    engine.add_policy(
        "policy.rego".to_string(),
        "package lib\nimport rego.v1\n\nadmin if input.role == \"admin\"\n".to_string(),
    )?;
    engine.add_policy(
        "policy.rego".to_string(),
        "package main\nimport rego.v1\n\n\n\nallow if data.lib.admin\n".to_string(),
    )?;
    let compiled = engine.compile_with_entrypoint(&Rc::from("data.main.allow"))?;
    let program = Compiler::compile_from_policy(&compiled, &["data.main.allow"])?;

    let mut lines = BTreeSet::new();
    for span in program.instruction_spans.iter().flatten() {
        if span.line == 0 {
            continue;
        }
        let source = &program.sources[span.source_index];
        let line = source
            .content
            .lines()
            .nth(span.line - 1)
            .unwrap_or_default();
        lines.insert(line.split_whitespace().next().unwrap_or_default());
    }
    assert_eq!(lines, BTreeSet::from(["admin", "allow"]));
    assert_eq!(program.sources.len(), 2);
    Ok(())
}

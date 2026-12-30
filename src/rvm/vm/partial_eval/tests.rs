// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use super::*;
use crate::explain::UnknownPath;
use crate::languages::rego::compiler::Compiler;
use crate::rvm::program::{FunctionInfo, RuleInfo, RuleType};
use crate::rvm::vm::VmError;
use crate::rvm::{Instruction, Program};
use crate::Engine;
use alloc::sync::Arc;
use alloc::vec;

fn vm(rego: &str) -> anyhow::Result<RegoVM> {
    let mut engine = Engine::new();
    engine.add_policy("p.rego".into(), rego.into())?;
    let compiled = engine.compile_with_entrypoint(&"data.test.allow".into())?;
    let mut vm = RegoVM::new();
    vm.load_program(Compiler::compile_from_policy(
        &compiled,
        &["data.test.allow"],
    )?);
    Ok(vm)
}

fn keys(paths: &[&str]) -> Vec<UnknownPath> {
    paths
        .iter()
        .map(|p| UnknownPath::input_keys(p.split('.')))
        .collect()
}

/// Partially evaluates `data.test.allow` with `input` and unknown
/// dotted `input` paths.
fn pe(rego: &str, input: &str, unknowns: &[&str]) -> anyhow::Result<PartialEvalResult> {
    let mut vm = vm(rego)?;
    vm.set_input(Value::from_json_str(input)?);
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = keys(unknowns);
    vm.set_partial_eval_settings(settings);
    Ok(vm.partial_eval("data.test.allow")?)
}

const TWO_CONDITIONS: &str = r#"package test
allow if {
  input.user.role == "admin"
  input.action == "delete"
}"#;

#[test]
fn reading_an_unknown_is_unsupported() -> anyhow::Result<()> {
    let result = pe("package test\nallow if input.u + 1 > 2", "{}", &["u"])?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    assert_eq!(result.result, Value::Undefined);
    assert!(result.residual_queries.is_empty());
    assert_eq!(
        result.warnings,
        vec![String::from(
            "partial evaluation unsupported: `Add` reads a value that depends on unknown input at p.rego:2:18"
        )]
    );
    // Without a read of the unknown path the concrete result is exact.
    let rego = "package test\nallow if input.k + 1 > 1";
    for (input, want) in [
        (r#"{"k": 1}"#, Value::from(true)),
        (r#"{"k": -1}"#, Value::Undefined),
    ] {
        let result = pe(rego, input, &["u"])?;
        assert_eq!(result.status, ResidualStatus::Exact, "{input}");
        assert_eq!(result.kind, RuleKind::Complete);
        assert_eq!(result.result, want, "{input}");
        assert!(result.residual_queries.is_empty());
        assert!(result.warnings.is_empty(), "{:?}", result.warnings);
    }
    Ok(())
}

#[test]
fn checks_on_unknowns_are_unsupported() -> anyhow::Result<()> {
    for (body, instruction) in [
        ("input.u", "Guard"),
        ("_v := input.u", "Guard"),
        ("input.u == 1", "Eq"),
        ("1 < input.u", "Lt"),
    ] {
        let rego = format!("package test\nallow if {body}");
        let result = pe(&rego, "{}", &["u"])?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{body}");
        let want = format!("`{instruction}` reads a value that depends on unknown input");
        assert!(
            result.warnings.len() == 1 && result.warnings[0].contains(&want),
            "{body}: {:?}",
            result.warnings
        );
        // The same check on known input is exact.
        let rego = rego.replace("input.u", "input.k");
        let result = pe(&rego, r#"{"k": 2}"#, &["u"])?;
        assert_eq!(result.status, ResidualStatus::Exact, "{body}");
        assert!(result.warnings.is_empty(), "{body}");
    }
    Ok(())
}

#[test]
fn unchecked_unknowns_are_unsupported() -> anyhow::Result<()> {
    let input = r#"{"k": 1, "user": {"name": "a"}}"#;
    let unknowns = &["u", "user.role"];
    let cases = [
        (
            "allow if { [1 | input.u] }",
            "a value that depends on unknown input is not checked",
        ),
        // The supplied part of `input.user` is incomplete.
        (
            "allow := input.user",
            "the rule value depends on unknown input",
        ),
    ];
    for (rules, want) in cases {
        let result = pe(&format!("package test\n{rules}"), input, unknowns)?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{rules}");
        let want = format!("partial evaluation unsupported: {want} at p.rego:2:");
        assert!(
            result.warnings.len() == 1 && result.warnings[0].starts_with(&want),
            "{rules}: {:?}",
            result.warnings
        );
    }
    let twins = [
        ("allow if { [1 | input.k] }", Value::from(true)),
        ("allow := input.user.name", Value::from("a")),
    ];
    for (rules, want) in twins {
        let result = pe(&format!("package test\n{rules}"), input, unknowns)?;
        assert_eq!(result.status, ResidualStatus::Exact, "{rules}");
        assert_eq!(result.result, want, "{rules}");
    }
    Ok(())
}

#[test]
fn assigning_a_supplied_parent_of_an_unknown_is_exact() -> anyhow::Result<()> {
    let rego = "package test\nallow if { u := input.user; u.name == \"a\" }";
    for (input, want) in [
        (r#"{"user": {"name": "a"}}"#, Value::from(true)),
        (r#"{"user": {"name": "b"}}"#, Value::Undefined),
        (r#"{"user": {}}"#, Value::Undefined),
    ] {
        let result = pe(rego, input, &["user.role"])?;
        assert_eq!(result.status, ResidualStatus::Exact, "{input}");
        assert_eq!(result.result, want, "{input}");
    }
    // Whether a missing `input.user` is defined depends on the unknown role.
    let result = pe(rego, "{}", &["user.role"])?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    let result = pe(
        "package test\nallow if { u := input.user; u.role == \"a\" }",
        r#"{"user": {"name": "a"}}"#,
        &["user.role"],
    )?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    Ok(())
}

#[test]
fn object_patterns_on_a_supplied_parent_of_an_unknown_are_exact() -> anyhow::Result<()> {
    let rego = "package test\nallow if { {\"name\": n} := input.user; n == \"a\" }";
    for (input, want) in [
        (r#"{"user": {"name": "a"}}"#, Value::from(true)),
        (r#"{"user": {"name": "b"}}"#, Value::Undefined),
    ] {
        let result = pe(rego, input, &["user.role"])?;
        assert_eq!(result.status, ResidualStatus::Exact, "{input}");
        assert_eq!(result.result, want, "{input}");
    }
    // The pattern's field, or whether `input.user` exists, is unknown.
    let role = "package test\nallow if { {\"role\": r} := input.user; r == \"a\" }";
    let unify = "package test\nallow if { {\"name\": n} = input.user; n == \"a\" }";
    for (rego, input) in [
        (role, r#"{"user": {"name": "a"}}"#),
        (rego, "{}"),
        (unify, "{}"),
    ] {
        let result = pe(rego, input, &["user.role"])?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{input}");
    }
    Ok(())
}

#[test]
fn repeated_evaluations_are_isolated() -> anyhow::Result<()> {
    let mut vm = vm(TWO_CONDITIONS)?;
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = keys(&["user", "action"]);
    vm.set_partial_eval_settings(settings.clone());
    let first = vm.partial_eval("data.test.allow")?;
    assert_eq!(first.status, ResidualStatus::Unsupported);
    // An unsupported evaluation leaves nothing behind.
    vm.set_input(Value::from_json_str(
        r#"{"user": {"role": "admin"}, "action": "delete"}"#,
    )?);
    vm.set_partial_eval_settings(PartialEvalSettings::default());
    let concrete = vm.partial_eval("data.test.allow")?;
    assert_eq!(concrete.status, ResidualStatus::Exact);
    assert_eq!(concrete.result, Value::from(true));
    assert!(concrete.warnings.is_empty());
    assert_eq!(
        vm.execute_entry_point_by_name("data.test.allow")?,
        Value::from(true)
    );
    vm.set_input(Value::new_object());
    vm.set_partial_eval_settings(settings);
    assert_eq!(vm.partial_eval("data.test.allow")?, first);
    Ok(())
}

#[test]
fn whole_input_unknown() -> anyhow::Result<()> {
    let mut vm = vm("package test\nallow if input.role == \"admin\"")?;
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = vec![UnknownPath::new(UnknownRoot::Input, [])];
    vm.set_partial_eval_settings(settings);
    // Comparisons with unknown input are not supported yet.
    let result = vm.partial_eval("data.test.allow")?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    vm.set_input(Value::new_object());
    assert!(matches!(
        vm.partial_eval("data.test.allow"),
        Err(ExplainError::UnknownValueSupplied { .. })
    ));
    Ok(())
}

#[test]
fn invalid_unknown_messages_render_paths() {
    let message = |unknowns: &[&str], input: &str| {
        pe(TWO_CONDITIONS, input, unknowns)
            .err()
            .map(|e| e.to_string())
    };
    assert_eq!(
        message(&["user", "user.role"], "{}").as_deref(),
        Some(r#"invalid unknown path `input["user"]["role"]`: overlaps `input["user"]`"#)
    );
    assert_eq!(
        message(&["a.b"], r#"{"a": {"b": 1}}"#).as_deref(),
        Some(r#"a value is supplied for unknown path `input["a"]["b"]`"#)
    );
    assert_eq!(message(&["a.b"], r#"{"a.b": 1}"#), None);
}

#[test]
fn parent_of_unknown_is_unsupported() -> anyhow::Result<()> {
    let unknowns = &["user.role"];
    for body in ["count(input.user) > 0", "input.user", "input == {}"] {
        let rego = format!("package test\nallow if {body}");
        let result = pe(&rego, r#"{"user": {"name": "a"}}"#, unknowns)?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{body}");
        assert_eq!(result.warnings.len(), 1);
    }
    // A sibling of the unknown path is known.
    let rego = "package test\nallow if count(input.user.name) > 0";
    let result = pe(rego, r#"{"user": {"name": "a"}}"#, unknowns)?;
    assert_eq!(result.status, ResidualStatus::Exact);
    assert_eq!(result.result, Value::from(true));
    Ok(())
}

#[test]
fn unchecked_reads_fail_closed() -> anyhow::Result<()> {
    let cases = [
        // Arithmetic.
        ("input.u + 1 > 2", ResidualStatus::Unsupported),
        ("input.k + 1 > 2", ResidualStatus::Exact),
        // Builtins.
        (
            r#"object.get(input, "u", 1) == 1"#,
            ResidualStatus::Unsupported,
        ),
        (r#"startswith(input.u, "x")"#, ResidualStatus::Unsupported),
        (r#"startswith(input.s, "x")"#, ResidualStatus::Exact),
        // Assignment without a check.
        ("_v := input.u", ResidualStatus::Unsupported),
        ("_v := input.k", ResidualStatus::Exact),
        ("x := input.u == 1", ResidualStatus::Unsupported),
        // Loops.
        ("some x in input.u; x == 1", ResidualStatus::Unsupported),
        (
            "some x in [1, 2]; input.u == x",
            ResidualStatus::Unsupported,
        ),
        ("some x in [1, 2]; input.k == x", ResidualStatus::Exact),
        (
            "every x in [1] { input.u == x }",
            ResidualStatus::Unsupported,
        ),
        // `not`.
        ("not input.u == 1", ResidualStatus::Unsupported),
        ("not input.u", ResidualStatus::Unsupported),
        ("not input.k == 2", ResidualStatus::Exact),
        // Comprehensions.
        (
            "count([x | x := input.u]) == 1",
            ResidualStatus::Unsupported,
        ),
        (
            "count([x | x := input.u; x == 1]) == 0",
            ResidualStatus::Unsupported,
        ),
        ("count([x | x := input.k]) == 1", ResidualStatus::Exact),
        // Collections.
        ("[input.u] == [1]", ResidualStatus::Unsupported),
        ("[input.k] == [1]", ResidualStatus::Exact),
        // Unknown against unknown, or as an index.
        ("input.u == input.w", ResidualStatus::Unsupported),
        ("[1, 2][input.u] == 2", ResidualStatus::Unsupported),
        ("[1, 2][input.k] == 2", ResidualStatus::Exact),
    ];
    for (body, want) in cases {
        let rego = format!("package test\nallow if {{ {body} }}");
        let result = pe(&rego, r#"{"k": 1, "s": "xy"}"#, &["u", "w"])?;
        assert_eq!(result.status, want, "{body}");
        assert_eq!(
            result.warnings.is_empty(),
            want == ResidualStatus::Exact,
            "{body}"
        );
    }
    // A checked assignment reads the unknown in a comparison, which is not
    // supported yet.
    let result = pe(
        "package test\nallow if { _v := input.u; _v == 1 }",
        "{}",
        &["u"],
    )?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    Ok(())
}

#[test]
fn calls_fail_closed() -> anyhow::Result<()> {
    let cases = [
        (
            "allow if f(input.u)\nf(x) if x == 1",
            ResidualStatus::Unsupported,
        ),
        ("allow if f(input.k)\nf(x) if x == 1", ResidualStatus::Exact),
        ("allow if h\nh if input.u == 1", ResidualStatus::Unsupported),
        // Helpers can't read an input root with unknowns.
        ("allow if h\nh if input.k == 1", ResidualStatus::Unsupported),
        ("allow if h\nh if data.x == null", ResidualStatus::Exact),
        ("allow if h\nh if true", ResidualStatus::Exact),
    ];
    for (rules, want) in cases {
        let rego = format!("package test\n{rules}");
        let r = pe(&rego, r#"{"k": 1}"#, &["u"])?;
        assert_eq!(r.status, want, "{rules}");
        let unsupported = want == ResidualStatus::Unsupported;
        assert_eq!(r.warnings.len(), usize::from(unsupported), "{rules}");
        if unsupported {
            assert_eq!(r.result, Value::Undefined, "{rules}");
        }
        // Warnings point at the policy, not at the entry stub.
        assert!(
            r.warnings
                .iter()
                .all(|w| w.contains(" at p.rego:") && !w.ends_with(":0:0")),
            "{rules}: {:?}",
            r.warnings
        );
    }
    Ok(())
}

#[test]
fn with_is_rejected_by_the_compiler() {
    let rego = "package test\nallow if { input.u == 1 with input as {} }";
    let err = vm(rego).err().map(|e| format!("{e:?}").to_lowercase());
    assert!(err.as_ref().is_some_and(|e| e.contains("with")), "{err:?}");
}

#[test]
fn invalid_unknowns_are_errors() -> anyhow::Result<()> {
    let cases: [(&[&str], &str, &str); 4] = [
        (&["user", "user.role"], "{}", "overlap"),
        (&["user.role", "user"], "{}", "overlap"),
        (&["a", "a"], "{}", "overlap"),
        (&["user.role"], r#"{"user": {"role": "x"}}"#, "supplied"),
    ];
    for (unknowns, input, want) in cases {
        let err = pe(TWO_CONDITIONS, input, unknowns);
        let err = err.err().and_then(|e| e.downcast::<ExplainError>().ok());
        let got = match err {
            Some(ExplainError::InvalidUnknownPath { .. }) => "overlap",
            Some(ExplainError::UnknownValueSupplied { .. }) => "supplied",
            _ => "other",
        };
        assert_eq!(got, want, "{unknowns:?}");
    }
    // Siblings and a supplied sibling value are fine.
    let input = r#"{"user": {"name": "x"}}"#;
    pe(TWO_CONDITIONS, input, &["user.role", "user.id", "action"])?;
    Ok(())
}

#[test]
fn suspendable_mode_is_an_error() -> anyhow::Result<()> {
    let mut vm = vm(TWO_CONDITIONS)?;
    vm.set_execution_mode(ExecutionMode::Suspendable);
    assert_eq!(
        vm.partial_eval("data.test.allow"),
        Err(ExplainError::PartialEvalSuspendable)
    );
    vm.set_execution_mode(ExecutionMode::RunToCompletion);
    vm.partial_eval("data.test.allow")?;
    Ok(())
}

#[cfg(feature = "azure_policy")]
#[test]
fn known_azure_entry_returns_do_not_consume_cached_input() -> anyhow::Result<()> {
    use crate::languages::azure_policy::{compiler, parser};

    let source = crate::lexer::Source::from_contents(
        "policy.json".into(),
        r#"{"if":{"field":"type","equals":"wanted"},"then":{"effect":"deny"}}"#.into(),
    )?;
    let rule = parser::parse_policy_rule(&source).map_err(|error| anyhow::anyhow!("{error}"))?;
    let program = compiler::compile_policy_rule(&rule)?;
    let mut machine = RegoVM::new();
    machine.load_program(Arc::new((*program).clone()));
    for resource_type in ["other", "wanted"] {
        machine.set_input(Value::from_json_str(&format!(
            r#"{{"resource":{{"type":"{resource_type}"}}}}"#
        ))?);
        let expected = machine.execute_entry_point_by_name("main")?;
        for unknowns in [vec![], keys(&["resource.u"])] {
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = unknowns;
            machine.set_partial_eval_settings(settings);
            let result = machine.partial_eval("main")?;
            assert_eq!(result.status, ResidualStatus::Exact, "{resource_type}");
            assert_eq!(result.result, expected);
        }
    }
    Ok(())
}

#[cfg(feature = "azure_policy")]
#[test]
fn context_unknowns_fail_closed() -> anyhow::Result<()> {
    use crate::languages::azure_policy::{compiler, parser};
    let run = |condition: &str| -> anyhow::Result<PartialEvalResult> {
        let json = format!(r#"{{"if": {condition}, "then": {{"effect": "deny"}}}}"#);
        let source = crate::lexer::Source::from_contents("policy.json".into(), json)?;
        let rule = parser::parse_policy_rule(&source).map_err(|e| anyhow::anyhow!("{e}"))?;
        let program = compiler::compile_policy_rule(&rule)?;
        let mut vm = RegoVM::new();
        vm.load_program(alloc::sync::Arc::new((*program).clone()));
        vm.set_input(Value::from_json_str(
            r#"{"resource": {}, "parameters": {}}"#,
        )?);
        vm.set_context(Value::from_json_str(
            r#"{"resourceGroup": {"location": "eastus"}}"#,
        )?);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![UnknownPath::new(
            UnknownRoot::Context,
            [
                PathSegment::Key("resourceGroup".into()),
                PathSegment::Key("name".into()),
            ],
        )];
        vm.set_partial_eval_settings(settings);
        Ok(vm.partial_eval("main")?)
    };
    let name = r#"{"value": "[resourceGroup().name]", "equals": "rg"}"#;
    let result = run(name)?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    let location = r#"{"value": "[resourceGroup().location]", "equals": "eastus"}"#;
    let result = run(location)?;
    assert_eq!(result.status, ResidualStatus::Exact);
    Ok(())
}

#[test]
fn a_recorder_cannot_be_installed() -> anyhow::Result<()> {
    struct Recorder;
    impl crate::explain::ExplanationRecorder for Recorder {}
    let mut vm = vm(TWO_CONDITIONS)?;
    vm.set_explanation_recorder(Box::new(Recorder));
    assert_eq!(
        vm.partial_eval("data.test.allow"),
        Err(ExplainError::PartialEvalWithRecorder)
    );
    assert!(vm.take_explanation_recorder().is_some());
    assert_eq!(
        vm.partial_eval("data.test.allow")?.status,
        ResidualStatus::Exact
    );
    Ok(())
}

#[test]
fn other_errors_after_a_read_are_unsupported() -> anyhow::Result<()> {
    // Compiled rule bodies absorb non-fatal errors, so the error is raised
    // outside a rule.
    let mut program = Program::new();
    program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
    program.add_instruction(
        Instruction::Eq {
            dest: 0,
            left: 0,
            right: 0,
        },
        None,
    );
    program.add_instruction(Instruction::LoadTrue { dest: 0 }, None);
    program.add_instruction(Instruction::LoadNull { dest: 1 }, None);
    program.add_instruction(
        Instruction::Lt {
            dest: 0,
            left: 0,
            right: 1,
        },
        None,
    );
    program.add_instruction(Instruction::Return { value: 0 }, None);
    program.add_entry_point("entry".into(), 0);
    let program = alloc::sync::Arc::new(program);
    let run = |unknowns: Vec<UnknownPath>| {
        let mut vm = RegoVM::new();
        vm.set_strict_builtin_errors(true);
        vm.load_program(program.clone());
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns;
        vm.set_partial_eval_settings(settings);
        vm.partial_eval("entry")
    };
    let result = run(keys(&["u"]))?;
    assert_eq!(result.status, ResidualStatus::Unsupported);
    assert_eq!(result.warnings.len(), 1);
    let context_u = UnknownPath::new(UnknownRoot::Context, [PathSegment::Key("u".into())]);
    for unknowns in [vec![], vec![context_u]] {
        let result = run(unknowns.clone());
        assert!(
            matches!(
                result,
                Err(ExplainError::Vm(VmError::ArithmeticError { .. }))
            ),
            "{unknowns:?}: {result:?}"
        );
    }
    Ok(())
}

#[test]
fn entry_points_returning_an_unknown_rule_kind_are_rejected() -> anyhow::Result<()> {
    let run = |entry_pc: usize, rule_type: RuleType, function: bool| {
        let mut program = Program::new();
        program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
        program.add_instruction(Instruction::Return { value: 0 }, None);
        program.add_entry_point("entry".into(), entry_pc);
        let mut rule = RuleInfo::new(
            "data.test.r".into(),
            rule_type,
            crate::Rc::new(vec![]),
            0,
            1,
        );
        if function {
            rule.function_info = Some(FunctionInfo {
                param_names: vec![],
                num_params: 0,
            });
        }
        program.rule_infos.push(rule);
        let mut vm = RegoVM::new();
        vm.load_program(alloc::sync::Arc::new(program));
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["u"]);
        vm.set_partial_eval_settings(settings);
        vm.partial_eval("entry")
    };
    assert_eq!(run(0, RuleType::Complete, false)?.kind, RuleKind::Complete);
    let unknown_kind = Err(ExplainError::PartialEvalUnknownRuleKind {
        entry: "entry".to_string(),
    });
    assert_eq!(run(0, RuleType::PartialSet, false), unknown_kind);
    assert_eq!(run(0, RuleType::Complete, true), unknown_kind);
    // A malformed entry point fails as the VM reports it.
    let result = run(9, RuleType::PartialSet, false);
    assert!(
        matches!(
            result,
            Err(ExplainError::Vm(VmError::EntryPointPcOutOfBounds { .. }))
        ),
        "{result:?}"
    );
    let mut program = Program::new();
    program.add_instruction(
        Instruction::CallRule {
            dest: 0,
            rule_index: 5,
        },
        None,
    );
    program.add_instruction(Instruction::Return { value: 0 }, None);
    program.add_entry_point("entry".into(), 0);
    program.rule_infos.push(RuleInfo::new(
        "data.test.r".into(),
        RuleType::PartialSet,
        crate::Rc::new(vec![]),
        0,
        1,
    ));
    let mut vm = RegoVM::new();
    vm.load_program(alloc::sync::Arc::new(program));
    let result = vm.partial_eval("entry");
    assert!(
        matches!(
            result,
            Err(ExplainError::Vm(VmError::RuleIndexOutOfBounds { .. }))
        ),
        "{result:?}"
    );
    Ok(())
}

#[test]
fn fatal_errors_are_not_unsupported() -> anyhow::Result<()> {
    let run = |rego: &str, unknown: &UnknownPath, max_instructions: Option<usize>| {
        let mut vm = vm(rego)?;
        vm.set_input(Value::from_json_str(
            r#"{"k": 1, "a": 1e308, "p": "([a-z]{1,64}){1,64}"}"#,
        )?);
        if let Some(max) = max_instructions {
            vm.set_max_instructions(max);
        }
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![unknown.clone()];
        vm.set_partial_eval_settings(settings);
        anyhow::Ok(vm.partial_eval("data.test.allow"))
    };
    let looping = "package test\nallow if {\n  _u := [1 | input.u]\n  input.k == 1\n  some i in numbers.range(1, 100000)\n  i < 0\n}";
    #[cfg(feature = "regex")]
    let regex = "package test\nallow if { _u := [1 | input.u]; regex.match(input.p, \"test\") }";
    let overflow = "package test\nallow if {\n  _u := [1 | input.u]\n  input.k == 1\n  y := input.a + input.a\n  y > 0\n}";
    // Nothing is flagged with an unknown under `context`, so those cases
    // only check that the error isn't lost; the unchecked unknown read under
    // `input` must not turn a later fatal error into Unsupported.
    let context_u = UnknownPath::new(UnknownRoot::Context, [PathSegment::Key("u".into())]);
    for unknown in [context_u, UnknownPath::input_keys(["u"])] {
        let result = run(looping, &unknown, Some(1000))?;
        assert!(
            matches!(
                result,
                Err(ExplainError::Vm(VmError::InstructionLimitExceeded { .. }))
            ),
            "{unknown:?}: {result:?}"
        );
        #[cfg(feature = "regex")]
        {
            let result = run(regex, &unknown, None)?;
            assert!(
                matches!(
                    result,
                    Err(ExplainError::Vm(VmError::RegexSizeLimitExceeded { .. }))
                ),
                "{unknown:?}: {result:?}"
            );
        }
        let result = run(overflow, &unknown, None)?;
        assert!(
            matches!(
                result,
                Err(ExplainError::Vm(VmError::NumericOverflow { .. }))
            ),
            "{unknown:?}: {result:?}"
        );
    }
    Ok(())
}

#[test]
fn host_await_identifiers_consume_unknowns() -> anyhow::Result<()> {
    for reference in ["input", "input.u"] {
        let source =
            format!("package test\nallow := __builtin_host_await(\"payload\", {reference})");
        for respond in [false, true] {
            let mut machine = vm(&source)?;
            machine.set_input(Value::new_object());
            if respond {
                let identifier = if reference == "input" {
                    Value::new_object()
                } else {
                    Value::Undefined
                };
                machine.set_host_await_responses([(identifier, [Value::Bool(true)])]);
            }
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = keys(&["u"]);
            machine.set_partial_eval_settings(settings);
            assert_eq!(
                machine.partial_eval("data.test.allow")?.status,
                ResidualStatus::Unsupported,
                "{reference}, respond={respond}"
            );
        }
    }
    for respond in [false, true] {
        let mut machine = vm("package test\nallow := __builtin_host_await(\"payload\", input.u)")?;
        machine.set_input(Value::from_json_str(r#"{"u":"ok"}"#)?);
        if respond {
            machine.set_host_await_responses([(Value::from("ok"), [Value::Bool(true)])]);
        }
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["other"]);
        machine.set_partial_eval_settings(settings);
        let result = machine.partial_eval("data.test.allow");
        if respond {
            let result = result?;
            assert_eq!(result.status, ResidualStatus::Exact);
            assert_eq!(result.result, Value::Bool(true));
        } else {
            assert!(
                matches!(
                    result,
                    Err(ExplainError::Vm(VmError::HostAwaitResponseMissing { .. }))
                ),
                "{result:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn missing_host_response_after_an_unknown_read_is_unsupported() -> anyhow::Result<()> {
    let mut machine = vm(
        "package test\nallow if not input.u\nallow if { not input.u; __builtin_host_await(1, \"id\") }",
    )?;
    machine.set_input(Value::new_object());
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = keys(&["u"]);
    machine.set_partial_eval_settings(settings);
    assert_eq!(
        machine.partial_eval("data.test.allow")?.status,
        ResidualStatus::Unsupported
    );
    Ok(())
}

#[test]
fn implicit_entry_results_consume_unknowns() -> anyhow::Result<()> {
    for ending in [
        None,
        Some(Instruction::DestructuringSuccess {}),
        Some(Instruction::Return { value: 0 }),
    ] {
        let mut program = Program::new();
        program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
        if let Some(ending) = ending {
            program.add_instruction(ending, None);
        }
        program.add_entry_point("entry".into(), 0);
        let mut machine = RegoVM::new();
        machine.load_program(Arc::new(program));
        machine.set_input(Value::new_object());
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["u"]);
        machine.set_partial_eval_settings(settings);
        assert_eq!(
            machine.partial_eval("entry")?.status,
            ResidualStatus::Unsupported
        );
        machine.set_partial_eval_settings(PartialEvalSettings::default());
        let result = machine.partial_eval("entry")?;
        assert_eq!(result.status, ResidualStatus::Exact);
        assert_eq!(result.result, Value::new_object());
    }
    Ok(())
}

#[test]
fn chained_index_skips_keys_after_known_undefined() -> anyhow::Result<()> {
    use crate::rvm::instructions::{ChainedIndexParams, LiteralOrRegister};

    let mut program = Program::new();
    program.literals.push(Value::from("missing"));
    let params_index = program
        .instruction_data
        .add_chained_index_params(ChainedIndexParams {
            dest: 1,
            root: 0,
            path_components: alloc::vec![
                LiteralOrRegister::Literal(0),
                LiteralOrRegister::Register(255),
            ],
        });
    program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
    program.add_instruction(Instruction::ChainedIndex { params_index }, None);
    program.add_instruction(Instruction::Return { value: 1 }, None);
    program.add_entry_point("entry".into(), 0);
    let mut machine = RegoVM::new();
    machine.load_program(Arc::new(program));
    machine.set_base_register_count(2);
    for input in ["{}", r#"{"missing":{}}"#] {
        machine.set_input(Value::from_json_str(input)?);
        for unknowns in [vec![], keys(&["u"])] {
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = unknowns;
            machine.set_partial_eval_settings(settings);
            let result = machine.partial_eval("entry");
            if input == "{}" {
                let result = result?;
                assert_eq!(result.status, ResidualStatus::Exact);
                assert_eq!(result.result, Value::Undefined);
            } else {
                assert!(
                    matches!(
                        result,
                        Err(ExplainError::Vm(VmError::RegisterIndexOutOfBounds {
                            index: 255,
                            ..
                        }))
                    ),
                    "{result:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn shadow_indexing_preserves_invalid_register_errors() -> anyhow::Result<()> {
    let mut program = Program::new();
    program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
    program.add_instruction(
        Instruction::Index {
            dest: 1,
            container: 0,
            key: 255,
        },
        None,
    );
    program.add_instruction(Instruction::Return { value: 1 }, None);
    program.add_entry_point("entry".into(), 0);
    let program = Arc::new(program);
    for unknowns in [vec![], keys(&["u"])] {
        let mut machine = RegoVM::new();
        machine.load_program(program.clone());
        machine.set_base_register_count(2);
        machine.set_input(Value::new_object());
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns;
        machine.set_partial_eval_settings(settings);
        let result = machine.partial_eval("entry");
        assert!(
            matches!(
                result,
                Err(ExplainError::Vm(VmError::RegisterIndexOutOfBounds {
                    index: 255,
                    ..
                }))
            ),
            "{result:?}"
        );
    }
    Ok(())
}

#[test]
fn b33_review_chained_undefined_prefix_skips_unreachable_register() -> anyhow::Result<()> {
    use crate::rvm::instructions::{ChainedIndexParams, LiteralOrRegister};

    // A compiler-produced reference allocates its key registers. Malformed
    // bytecode is needed to distinguish an unreachable register error.
    let mut program = Program::new();
    program.literals.push(Value::from("missing"));
    let params_index = program
        .instruction_data
        .add_chained_index_params(ChainedIndexParams {
            dest: 1,
            root: 0,
            path_components: vec![
                LiteralOrRegister::Literal(0),
                LiteralOrRegister::Register(255),
            ],
        });
    program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
    program.add_instruction(Instruction::ChainedIndex { params_index }, None);
    program.add_instruction(Instruction::Return { value: 1 }, None);
    program.add_entry_point("entry".into(), 0);
    let program = Arc::new(program);
    for (input, unknowns, status) in [
        (Value::new_object(), keys(&["u"]), ResidualStatus::Exact),
        (
            Value::new_object(),
            keys(&["missing.child"]),
            ResidualStatus::Unsupported,
        ),
        (
            Value::new_object(),
            keys(&["missing"]),
            ResidualStatus::Unsupported,
        ),
        (
            Value::Undefined,
            vec![UnknownPath::new(UnknownRoot::Input, [])],
            ResidualStatus::Unsupported,
        ),
    ] {
        let mut machine = RegoVM::new();
        machine.load_program(program.clone());
        machine.set_base_register_count(2);
        machine.set_input(input);
        assert_eq!(
            machine.execute_entry_point_by_name("entry")?,
            Value::Undefined
        );
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns;
        machine.set_partial_eval_settings(settings);
        let result = machine.partial_eval("entry")?;
        assert_eq!(result.status, status, "{result:?}");
        assert_eq!(result.result, Value::Undefined);
        assert!(result.residual_queries.is_empty());
        assert_eq!(
            result.warnings.len(),
            usize::from(status == ResidualStatus::Unsupported)
        );
    }

    // With a defined intermediate object, the same bad register is reachable.
    let mut machine = RegoVM::new();
    machine.load_program(program);
    machine.set_base_register_count(2);
    machine.set_input(Value::from_json_str(r#"{"missing":{}}"#)?);
    let expected = VmError::RegisterIndexOutOfBounds {
        index: 255,
        pc: 1,
        register_count: 2,
    };
    assert_eq!(
        machine.execute_entry_point_by_name("entry"),
        Err(expected.clone())
    );
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = keys(&["missing.child"]);
    machine.set_partial_eval_settings(settings);
    assert_eq!(
        machine.partial_eval("entry"),
        Err(ExplainError::Vm(expected.clone()))
    );

    // An undefined root does not skip the first key: dispatch tries it before
    // deciding whether later keys are unreachable.
    let mut first_key_program = machine.get_program().as_ref().clone();
    first_key_program.instruction_data.chained_index_params[usize::from(params_index)]
        .path_components = vec![LiteralOrRegister::Register(255)];
    machine.load_program(Arc::new(first_key_program));
    machine.set_input(Value::Undefined);
    assert_eq!(
        machine.execute_entry_point_by_name("entry"),
        Err(expected.clone())
    );
    assert_eq!(
        machine.partial_eval("entry"),
        Err(ExplainError::Vm(expected))
    );
    Ok(())
}

#[test]
fn b33_review_compiled_chained_prefix_keeps_siblings_exact() -> anyhow::Result<()> {
    for (input, status, want) in [
        (
            r#"{"key":"child"}"#,
            ResidualStatus::Unsupported,
            Value::Undefined,
        ),
        (
            r#"{"key":"sibling"}"#,
            ResidualStatus::Exact,
            Value::Undefined,
        ),
        (
            r#"{"key":"sibling","missing":{"sibling":1}}"#,
            ResidualStatus::Exact,
            Value::from(1),
        ),
    ] {
        let mut machine = vm("package test\nallow := input.missing[input.key]")?;
        assert!(machine
            .get_program()
            .instructions
            .iter()
            .any(|i| matches!(i, Instruction::ChainedIndex { .. })));
        machine.set_input(Value::from_json_str(input)?);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["missing.child"]);
        machine.set_partial_eval_settings(settings);
        let report = machine.partial_eval("data.test.allow")?;
        assert_eq!(report.status, status, "{input}: {report:?}");
        assert_eq!(report.result, want, "{input}");
    }
    Ok(())
}

#[test]
fn b33_review_numeric_object_keys_and_exact_array_numbers() -> anyhow::Result<()> {
    use alloc::collections::BTreeMap;

    let source = "package test\nallow if input.xs[input.key] == 1";
    for key in [
        Value::from(4_294_967_296_u64),
        Value::from(u64::MAX),
        Value::from(u128::MAX),
        Value::from(-1),
        Value::from(1.5_f64),
        Value::from(1.0_f64),
    ] {
        let input = Value::from(BTreeMap::from([
            (Value::from("key"), key.clone()),
            (
                Value::from("xs"),
                Value::from(BTreeMap::from([(key.clone(), Value::from(1))])),
            ),
        ]));
        let mut machine = vm(source)?;
        machine.set_input(input);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["u"]);
        machine.set_partial_eval_settings(settings);
        let report = machine.partial_eval("data.test.allow")?;
        assert_eq!(report.status, ResidualStatus::Exact, "{key:?}: {report:?}");
        assert_eq!(report.result, Value::Bool(true), "{key:?}");
    }
    for (key, want) in [
        (Value::from(-1), Value::Undefined),
        (Value::from(1.5_f64), Value::Undefined),
        (Value::from(1.0_f64), Value::Bool(true)),
    ] {
        let mut machine = vm(source)?;
        machine.set_input(Value::from(BTreeMap::from([
            (Value::from("key"), key),
            (
                Value::from("xs"),
                Value::from(vec![Value::from(0), Value::from(1)]),
            ),
        ])));
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = keys(&["u"]);
        machine.set_partial_eval_settings(settings);
        let report = machine.partial_eval("data.test.allow")?;
        assert_eq!(report.status, ResidualStatus::Exact, "{report:?}");
        assert_eq!(report.result, want);
    }
    Ok(())
}

#[test]
fn b33_review_large_numeric_object_unknowns_still_fail_closed() -> anyhow::Result<()> {
    use alloc::collections::BTreeMap;

    for index in [4_294_967_296_u64, u64::MAX] {
        let mut machine = vm("package test\nallow := input.xs[input.key]")?;
        let input = |xs| {
            Value::from(BTreeMap::from([
                (Value::from("key"), Value::from(index)),
                (Value::from("xs"), xs),
            ]))
        };
        machine.set_input(input(Value::new_object()));
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![UnknownPath::new(
            UnknownRoot::Input,
            [PathSegment::Key("xs".into()), PathSegment::Index(index)],
        )];
        machine.set_partial_eval_settings(settings);
        let report = machine.partial_eval("data.test.allow")?;
        assert_eq!(
            report.status,
            ResidualStatus::Unsupported,
            "{index}: {report:?}"
        );
        machine.set_input(input(Value::from(BTreeMap::from([(
            Value::from(index),
            Value::from(1),
        )]))));
        assert!(matches!(
            machine.partial_eval("data.test.allow"),
            Err(ExplainError::UnknownValueSupplied { .. })
        ));
    }
    Ok(())
}

#[cfg(target_pointer_width = "32")]
#[test]
fn b33_review_32bit_array_overflow_is_not_an_in_range_index() -> anyhow::Result<()> {
    use alloc::collections::BTreeMap;

    let mut machine = vm("package test\nallow := input.xs[input.key]")?;
    for key in [4_294_967_296_u64, 4_294_967_297_u64] {
        machine.set_input(Value::from(BTreeMap::from([
            (Value::from("key"), Value::from(key)),
            (
                Value::from("xs"),
                Value::from(vec![Value::from(10), Value::from(11)]),
            ),
        ])));
        assert_eq!(
            machine.execute_entry_point_by_name("data.test.allow")?,
            Value::Undefined,
            "overflowing array index {key}"
        );
    }
    Ok(())
}

#[cfg(target_pointer_width = "32")]
#[test]
fn b33_review_32bit_exact_result_survives_unknown_index_completion() -> anyhow::Result<()> {
    let source = "package test\nallow if { not input.xs[4294967296] == 1 }";
    let mut machine = vm(source)?;
    machine.set_input(Value::from_json_str(r#"{"xs":[]}"#)?);
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = vec![UnknownPath::new(
        UnknownRoot::Input,
        [PathSegment::Key("xs".into()), PathSegment::Index(0)],
    )];
    machine.set_partial_eval_settings(settings);
    let report = machine.partial_eval("data.test.allow")?;
    // Rejecting overflow in Value indexing permits Exact(true); tracking the
    // current 32-bit alias instead must fail closed. Either must be sound.
    if report.status == ResidualStatus::Exact {
        machine.set_input(Value::from_json_str(r#"{"xs":[1]}"#)?);
        machine.set_partial_eval_settings(PartialEvalSettings::default());
        assert_eq!(
            report.result,
            machine.execute_entry_point_by_name("data.test.allow")?,
            "an Exact result must survive completion of unknown input.xs[0]"
        );
    } else {
        assert_eq!(report.status, ResidualStatus::Unsupported, "{report:?}");
    }
    Ok(())
}

#[test]
fn unknowns_index_values_as_rego_does() -> anyhow::Result<()> {
    use alloc::collections::{BTreeMap, BTreeSet};
    let run = |input: Value, segments: [PathSegment; 2]| {
        let mut vm = vm(TWO_CONDITIONS)?;
        vm.set_input(input);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![UnknownPath::new(UnknownRoot::Input, segments)];
        vm.set_partial_eval_settings(settings);
        anyhow::Ok(vm.partial_eval("data.test.allow").map(|_| ()))
    };
    let field =
        |name: &str, value: Value| Value::from(BTreeMap::from([(Value::from(name), value)]));
    let xs0 = || [PathSegment::Key("xs".into()), PathSegment::Index(0)];
    let supplied = |path: &str| Err(ExplainError::UnknownValueSupplied { path: path.into() });

    // Rego reads `input.xs[0]` from a number key and `input.s.a` from a set.
    let numbered = Value::from(BTreeMap::from([(Value::from(0), Value::from(1))]));
    assert_eq!(
        run(field("xs", numbered), xs0())?,
        supplied(r#"input["xs"][0]"#)
    );
    let set = Value::from(BTreeSet::from([Value::from("a")]));
    let s_a = [PathSegment::Key("s".into()), PathSegment::Key("a".into())];
    assert_eq!(run(field("s", set), s_a)?, supplied(r#"input["s"]["a"]"#));
    Ok(())
}

#[test]
fn indexed_unknown_reads_fail_closed() -> anyhow::Result<()> {
    for (input, unknowns, status, result) in [
        (
            r#"{"xs":[]}"#,
            vec![UnknownPath::new(
                UnknownRoot::Input,
                [PathSegment::Key("xs".into()), PathSegment::Index(1)],
            )],
            ResidualStatus::Unsupported,
            Value::Undefined,
        ),
        (
            r#"{"xs":[0,1]}"#,
            vec![],
            ResidualStatus::Exact,
            Value::Bool(true),
        ),
    ] {
        let mut machine = vm("package test\nallow if input.xs[1] == 1")?;
        machine.set_input(Value::from_json_str(input)?);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns;
        machine.set_partial_eval_settings(settings);
        let report = machine.partial_eval("data.test.allow")?;
        assert_eq!(report.status, status, "{report:?}");
        assert_eq!(report.result, result);
    }
    Ok(())
}

#[test]
fn whole_input_is_unknown_only_when_not_set() -> anyhow::Result<()> {
    let mut vm = vm("package test\nallow := 5")?;
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = vec![UnknownPath::new(UnknownRoot::Input, [])];
    vm.set_partial_eval_settings(settings);
    let result = vm.partial_eval("data.test.allow")?;
    assert_eq!(result.status, ResidualStatus::Exact);
    assert_eq!(result.result, Value::from(5));

    vm.set_input(Value::Null);
    let error = vm.partial_eval("data.test.allow").map(|_| ());
    assert_eq!(
        error.map_err(|e| e.to_string()),
        Err("a value is supplied for unknown path `input`".into())
    );
    Ok(())
}

#[test]
fn context_and_index_unknowns_are_validated() -> anyhow::Result<()> {
    let run = |unknowns: Vec<UnknownPath>, input: &str, context: Option<&str>| {
        let mut vm = vm(TWO_CONDITIONS)?;
        vm.set_input(Value::from_json_str(input)?);
        if let Some(context) = context {
            vm.set_context(Value::from_json_str(context)?);
        }
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns;
        vm.set_partial_eval_settings(settings);
        anyhow::Ok(
            vm.partial_eval("data.test.allow")
                .map_err(|e| e.to_string()),
        )
    };
    let context_u = || UnknownPath::new(UnknownRoot::Context, [PathSegment::Key("u".into())]);
    let xs0 = || {
        UnknownPath::new(
            UnknownRoot::Input,
            [PathSegment::Key("xs".into()), PathSegment::Index(0)],
        )
    };
    let whole = |root| UnknownPath::new(root, []);
    let supplied = |path: &str| Err(format!("a value is supplied for unknown path `{path}`"));

    assert_eq!(
        run(vec![context_u()], "{}", Some(r#"{"u": 1}"#))?.map(|_| ()),
        supplied(r#"context["u"]"#)
    );
    run(vec![context_u()], "{}", Some(r#"{"v": 1}"#))?.map_err(anyhow::Error::msg)?;
    // Context is undefined until it is set, so null is a value.
    assert_eq!(
        run(vec![whole(UnknownRoot::Context)], "{}", Some("null"))?.map(|_| ()),
        supplied("context")
    );
    run(vec![whole(UnknownRoot::Context)], "{}", None)?.map_err(anyhow::Error::msg)?;

    assert_eq!(
        run(vec![xs0()], r#"{"xs": [5]}"#, None)?.map(|_| ()),
        supplied(r#"input["xs"][0]"#)
    );
    run(vec![xs0()], r#"{"xs": []}"#, None)?.map_err(anyhow::Error::msg)?;
    // A string key is not the number index.
    run(vec![xs0()], r#"{"xs": {"0": 1}}"#, None)?.map_err(anyhow::Error::msg)?;

    // Paths under different roots don't overlap; a whole root overlaps its paths.
    let input_u = UnknownPath::input_keys(["u"]);
    run(vec![input_u.clone(), context_u()], "{}", None)?.map_err(anyhow::Error::msg)?;
    assert_eq!(
        run(vec![input_u, whole(UnknownRoot::Input)], "{}", None)?.map(|_| ()),
        Err(r#"invalid unknown path `input`: overlaps `input["u"]`"#.into())
    );
    // Keys are quoted as JSON strings.
    let odd = UnknownPath::input_keys(["a\"b", ""]);
    assert_eq!(
        run(vec![odd.clone(), odd], "{}", None)?.map(|_| ()),
        Err(r#"invalid unknown path `input["a\"b"][""]`: overlaps `input["a\"b"][""]`"#.into())
    );
    Ok(())
}

#[test]
fn rule_conflicts_from_unknowns_are_unsupported() -> anyhow::Result<()> {
    // `input.u` is undefined here, so both values are produced. No known value does that.
    for rule in [
        r#"allow := 1 if not input.u == 1
allow := 2 if not input.u == 2"#,
        r#"f(_) := 1 if not input.u == 1
f(_) := 2 if not input.u == 2
allow := f(0)"#,
    ] {
        let result = pe(&format!("package test\n{rule}"), "{}", &["u"])?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{rule}");
    }
    // Without a read of the unknown the conflict is an error.
    let result = pe(
        &format!(
            "package test\n{}",
            r#"allow := 1 if not input.k == 1
allow := 2 if not input.k == 2"#
        ),
        "{}",
        &["u"],
    );
    let error = result.as_ref().err().and_then(|e| e.downcast_ref());
    assert!(matches!(
        error,
        Some(&ExplainError::Vm(VmError::RuleConflict { .. }))
    ));
    Ok(())
}

#[test]
fn else_after_an_unknown_value_is_unsupported() -> anyhow::Result<()> {
    // The body has no value only because `input.u` is undefined here.
    for rule in [
        "allow := input.u if { true } else := 5",
        "default allow := 5\nallow := input.u if { true }",
        "allow := input.u[_] if { true } else := 5",
    ] {
        let result = pe(&format!("package test\n{rule}"), "{}", &["u"])?;
        assert_eq!(result.status, ResidualStatus::Unsupported, "{rule}");
    }
    let rule = "allow := input.k if { true } else := 5";
    let result = pe(&format!("package test\n{rule}"), "{}", &["u"])?;
    assert_eq!(result.status, ResidualStatus::Exact);
    assert_eq!(result.result, Value::from(5));
    Ok(())
}

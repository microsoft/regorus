// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// Acceptance gate: consuming an untrusted compiled-policy blob must fail closed. Corrupt
// current-version sections, truncation, trailing data, and forged lengths are errors rather than
// silent fallbacks to an empty or partial program. Legacy versions retain their documented
// recompilation path.
#![cfg(feature = "rvm")]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::print_stdout)]

use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::program::DeserializationResult;
use regorus::rvm::{Program, RegoVM};
use regorus::{Engine, Rc, Value};

const HDR: usize = 25; // MAGIC(4) version(4) 4x len(4) rego_v0(1)

fn sample_program() -> Program {
    let mut p = Program::new();
    p.entry_points.insert("main".to_string(), 0usize);
    p.rule_tree = regorus::Value::from(7i64);
    p.rego_v0 = false;
    p
}

fn sample() -> Vec<u8> {
    sample_program().serialize_binary().expect("serialize")
}

fn u32_at(b: &[u8], off: usize) -> usize {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]]) as usize
}

fn consume(bytes: &[u8]) -> Result<DeserializationResult, String> {
    Program::deserialize_binary(bytes)
}

/// Byte offsets of the four extensible sections, derived from the header we know we produced.
fn sections(
    b: &[u8],
) -> (
    std::ops::Range<usize>,
    std::ops::Range<usize>,
    std::ops::Range<usize>,
    std::ops::Range<usize>,
) {
    let ep = u32_at(b, 8);
    let so = u32_at(b, 12);
    let li = u32_at(b, 16);
    let rt = u32_at(b, 20);
    let a = HDR..HDR + ep;
    let bs = a.end..a.end + so;
    let cs = bs.end..bs.end + li;
    let ds = cs.end..cs.end + rt;
    (a, bs, cs, ds)
}

#[test]
fn valid_blob_round_trips_and_is_within_limits() {
    let blob = sample();
    let got = consume(&blob).expect("a well-formed blob must consume");
    match got {
        DeserializationResult::Complete(p) => {
            assert!(
                !p.needs_recompilation,
                "a valid blob must not ask for recompilation"
            );
            p.validate_limits()
                .expect("valid program must pass its own limits");
            assert_eq!(p.entry_points.len(), 1);
            assert_eq!(p.rule_tree, regorus::Value::from(7i64));
        }
        DeserializationResult::Partial(p) => {
            panic!(
                "a well-formed current-version blob came back Partial (needs_recompilation={})",
                p.needs_recompilation
            );
        }
    }
}

#[test]
fn magic_mismatch_is_rejected() {
    let mut blob = sample();
    blob[0] = b'X';
    let err = consume(&blob).expect_err("bad magic must be rejected");
    assert!(
        err.to_lowercase().contains("magic"),
        "unexpected message: {err}"
    );
}

#[test]
fn future_version_is_rejected() {
    let mut blob = sample();
    blob[4..8].copy_from_slice(&(Program::SERIALIZATION_VERSION + 1).to_le_bytes());
    let err = consume(&blob).expect_err("a future version must be rejected");
    assert!(
        err.to_lowercase().contains("version"),
        "unexpected message: {err}"
    );
}

#[test]
fn legacy_versions_still_take_the_recompile_path() {
    // Pinned on purpose: the decision above is about CURRENT-version blobs only. Do not turn the
    // documented legacy path into an error.
    for v in 1..=6u32 {
        let mut blob = sample();
        blob[4..8].copy_from_slice(&v.to_le_bytes());
        match consume(&blob)
            .unwrap_or_else(|e| panic!("version {v} must be accepted as legacy: {e}"))
        {
            DeserializationResult::Partial(p) => assert!(
                p.needs_recompilation,
                "legacy version {v} must set needs_recompilation"
            ),
            DeserializationResult::Complete(p) => panic!(
                "legacy version {v} came back Complete (needs_recompilation={})",
                p.needs_recompilation
            ),
        }
    }
}

#[test]
fn truncated_blob_is_rejected() {
    let blob = sample();
    for cut in [1usize, 4, 9, 20, 24, 25, blob.len() / 2, blob.len() - 1] {
        if cut >= blob.len() {
            continue;
        }
        let err =
            consume(&blob[..blob.len() - cut]).expect_err("truncation at -{cut} must be rejected");
        assert!(!err.is_empty(), "empty error for truncation at -{cut}");
    }
}

#[test]
fn trailing_data_is_rejected() {
    let mut blob = sample();
    blob.extend_from_slice(b"trailing");
    let err = consume(&blob).expect_err("trailing data must be rejected");
    assert!(
        err.to_lowercase().contains("trailing"),
        "unexpected message: {err}"
    );
}

#[test]
fn trailing_data_inside_each_section_is_rejected() {
    let blob = sample();
    let (entry_points, sources, literals, rule_tree) = sections(&blob);
    for (name, length_offset, end) in [
        ("Entry points", 8, entry_points.end),
        ("Sources", 12, sources.end),
        ("Literals", 16, literals.end),
        ("Rule tree", 20, rule_tree.end),
        ("Program structure", rule_tree.end, blob.len()),
    ] {
        let mut corrupt = blob.clone();
        corrupt.insert(end, 0x99);
        let length = u32::try_from(u32_at(&blob, length_offset) + 1).unwrap();
        corrupt[length_offset..length_offset + 4].copy_from_slice(&length.to_le_bytes());
        let err = consume(&corrupt).unwrap_err();
        assert!(err.contains(name), "{name}: unexpected error: {err}");
        assert!(err.contains("trailing"), "{name}: unexpected error: {err}");
    }
}

#[test]
fn invalid_language_version_flag_is_rejected() {
    let mut blob = sample();
    blob[24] = 2;
    let err = consume(&blob).expect_err("non-boolean language version flag must be rejected");
    assert!(err.contains("rego_v0"), "unexpected error: {err}");
}

#[test]
fn unresolved_builtins_still_require_recompilation() {
    let mut program = Program::new();
    program
        .builtin_info_table
        .push(regorus::rvm::program::BuiltinInfo {
            name: "unknown.future_builtin".to_string(),
            num_args: 0,
        });
    let blob = program.serialize_binary().unwrap();
    match consume(&blob).unwrap() {
        DeserializationResult::Partial(program) => {
            assert!(program.needs_recompilation);
            assert_eq!(program.builtin_info_table.len(), 1);
        }
        DeserializationResult::Complete(_) => panic!("unresolved builtin was marked complete"),
    }
}

#[test]
fn serialized_policy_preserves_true_false_and_undefined_results() {
    let mut engine = Engine::new();
    engine
        .add_policy(
            "test.rego".to_string(),
            "package test\nallow := input.allowed".to_string(),
        )
        .unwrap();
    let entry_point = "data.test.allow";
    let policy = engine
        .compile_with_entrypoint(&Rc::from(entry_point))
        .unwrap();
    let original = Compiler::compile_from_policy(&policy, &[entry_point]).unwrap();
    let decoded = match consume(&original.serialize_binary().unwrap()).unwrap() {
        DeserializationResult::Complete(program) => program,
        DeserializationResult::Partial(_) => panic!("compiled policy requires recompilation"),
    };
    let mut vm = RegoVM::new();
    vm.load_program(std::sync::Arc::new(decoded));
    for (input, expected) in [
        (r#"{"allowed":true}"#, Value::Bool(true)),
        (r#"{"allowed":false}"#, Value::Bool(false)),
        ("{}", Value::Undefined),
    ] {
        let input = Value::from_json_str(input).unwrap();
        engine.set_input(input.clone());
        vm.set_input(input);
        assert_eq!(
            vm.execute_entry_point_by_name(entry_point).unwrap(),
            expected
        );
        assert_eq!(engine.eval_rule(entry_point.to_string()).unwrap(), expected);
    }
}

#[test]
fn corrupted_rule_tree_is_an_error_not_a_silent_recompile() {
    let mut blob = sample();
    let (_, _, _, d) = sections(&blob);
    assert!(
        !d.is_empty(),
        "test program must have a non-empty rule tree"
    );
    for byte in blob[d.clone()].iter_mut() {
        *byte = byte.wrapping_add(0x5a);
    }
    match consume(&blob) {
        Err(err) => {
            println!("corrupt rule tree rejected: {err}");
        }
        Ok(DeserializationResult::Partial(p)) => panic!(
            "RED: a corrupt rule_tree section was swallowed as needs_recompilation={} \
             (rule_tree replaced with {}); a current-version blob must be rejected",
            p.needs_recompilation, p.rule_tree
        ),
        Ok(DeserializationResult::Complete(p)) => panic!(
            "RED: a corrupt rule_tree section produced a Complete program (rule_tree={})",
            p.rule_tree
        ),
    }
}

#[test]
fn corrupted_program_section_is_an_error_not_a_silent_recompile() {
    let mut blob = sample();
    let (_, _, _, d) = sections(&blob);
    let bin_len_at = d.end + 4; // binary_len u32 then the postcard Program
    assert!(
        bin_len_at + 4 <= blob.len(),
        "blob too small to have a program section"
    );
    for byte in blob[bin_len_at..].iter_mut() {
        *byte = byte.wrapping_add(0xa5);
    }
    match consume(&blob) {
        Err(err) => println!("corrupt program section rejected: {err}"),
        Ok(DeserializationResult::Partial(p)) => panic!(
            "RED: a corrupt Program section was swallowed (needs_recompilation={}, instructions={}, \
             entry_points={}); executing that program would evaluate an empty instruction table",
            p.needs_recompilation,
            p.instructions.len(),
            p.entry_points.len()
        ),
        Ok(DeserializationResult::Complete(p)) => panic!(
            "RED: corrupt Program section came back Complete with {} instructions",
            p.instructions.len()
        ),
    }
}

#[test]
fn forged_section_lengths_are_rejected_without_allocating() {
    let blob = sample();
    for off in [8usize, 12, 16, 20] {
        let mut b = blob.clone();
        b[off..off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        let err = consume(&b).expect_err("a forged section length must be rejected");
        assert!(!err.is_empty(), "empty error for forged length at {off}");
    }
    #[cfg(target_os = "linux")]
    {
        let status =
            std::fs::read_to_string("/proc/self/status").expect("read process memory statistics");
        let rss = status
            .lines()
            .find_map(|line| {
                line.strip_prefix("VmHWM:")
                    .and_then(|value| value.split_whitespace().next())
            })
            .expect("VmHWM memory statistic")
            .parse::<u64>()
            .expect("numeric peak RSS");
        assert!(
            rss < 300_000,
            "consume peaked at {rss} kB from a forged section length"
        );
    }
}

#[test]
fn json_programs_from_older_formats_need_recompilation() {
    let mut p = Program::new();
    p.entry_points.insert("main".to_string(), 0usize);
    let json = p.serialize_json().expect("serialize");
    assert!(!Program::deserialize_json(&json)
        .expect("current version")
        .needs_recompilation());

    let mut doc: serde_json::Value = serde_json::from_str(&json).unwrap();
    doc["metadata"]
        .as_object_mut()
        .unwrap()
        .remove("serialization_version");
    assert!(Program::deserialize_json(&doc.to_string())
        .expect("unversioned")
        .needs_recompilation());

    doc["metadata"]["serialization_version"] = (Program::SERIALIZATION_VERSION + 1).into();
    assert!(Program::deserialize_json(&doc.to_string()).is_err());
}

#[test]
fn current_blobs_pass_the_preflight_check() {
    assert_eq!(Program::can_deserialize(&sample()), Ok(true));
}

#[test]
fn resaved_legacy_programs_still_need_recompilation() {
    let mut blob = sample();
    blob[4..8].copy_from_slice(&6u32.to_le_bytes());
    let DeserializationResult::Partial(legacy) = consume(&blob).expect("version 6") else {
        panic!("version 6 must load as Partial");
    };
    let resaved = legacy.serialize_binary().expect("re-serialize");
    match consume(&resaved).expect("re-saved") {
        DeserializationResult::Partial(p) => assert!(p.needs_recompilation),
        DeserializationResult::Complete(_) => {
            panic!("a re-saved legacy program came back Complete")
        }
    }

    let mut doc: serde_json::Value =
        serde_json::from_str(&sample_program().serialize_json().expect("json")).unwrap();
    doc["metadata"]
        .as_object_mut()
        .unwrap()
        .remove("serialization_version");
    let unversioned = Program::deserialize_json(&doc.to_string()).expect("unversioned");
    let resaved = unversioned.serialize_binary().expect("re-serialize");
    assert!(matches!(
        consume(&resaved).expect("re-saved json"),
        DeserializationResult::Partial(_)
    ));
}

#[test]
fn legacy_flag_survives_cross_format_resaves() {
    let mut blob = sample();
    blob[4..8].copy_from_slice(&6u32.to_le_bytes());
    let DeserializationResult::Partial(legacy) = consume(&blob).expect("version 6") else {
        panic!("version 6 must load as Partial");
    };

    // Binary v6 -> JSON -> JSON load -> binary.
    let json = legacy.serialize_json().expect("json");
    let doc: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(
        doc["metadata"]["serialization_version"],
        Program::SERIALIZATION_VERSION
    );
    assert_eq!(doc["metadata"]["needs_recompilation"], true);
    let from_json = Program::deserialize_json(&json).expect("re-saved json");
    assert!(from_json.needs_recompilation());
    assert!(matches!(
        consume(&from_json.serialize_binary().unwrap()).expect("json -> binary"),
        DeserializationResult::Partial(_)
    ));

    // Unversioned JSON -> JSON -> JSON load.
    let mut doc: serde_json::Value =
        serde_json::from_str(&sample_program().serialize_json().expect("json")).unwrap();
    doc["metadata"]
        .as_object_mut()
        .unwrap()
        .remove("serialization_version");
    let unversioned = Program::deserialize_json(&doc.to_string()).expect("unversioned");
    let again = Program::deserialize_json(&unversioned.serialize_json().unwrap()).unwrap();
    assert!(again.needs_recompilation());
}

#[test]
fn json_programs_with_older_or_malformed_versions_need_recompilation() {
    let json = sample_program().serialize_json().expect("json");
    for version in [
        serde_json::json!(0),
        serde_json::json!(6),
        serde_json::json!("7"),
        serde_json::Value::Null,
    ] {
        let mut doc: serde_json::Value = serde_json::from_str(&json).unwrap();
        doc["metadata"]["serialization_version"] = version.clone();
        let program = Program::deserialize_json(&doc.to_string())
            .unwrap_or_else(|e| panic!("version {version} must load: {e}"));
        assert!(
            program.needs_recompilation(),
            "version {version} must need recompilation"
        );
    }
}

#[test]
fn legacy_compiled_programs_keep_what_recompilation_needs() {
    let entry_point = "data.test.r";
    for (rego_v0, policy) in [
        (
            false,
            "package test\ndefault r := \"d\"\nr := 1 if {\n  _ := input.missing\n}\n",
        ),
        (
            true,
            "package test\ndefault r = \"d\"\nr = 1 {\n  _ := input.missing\n}\n",
        ),
    ] {
        let mut engine = Engine::new();
        engine.set_rego_v0(rego_v0);
        engine
            .add_policy("legacy.rego".to_string(), policy.to_string())
            .unwrap();
        let compiled = engine
            .compile_with_entrypoint(&Rc::from(entry_point))
            .unwrap();
        let program = Compiler::compile_from_policy(&compiled, &[entry_point]).unwrap();

        let mut blob = program.serialize_binary().unwrap();
        blob[4..8].copy_from_slice(&6u32.to_le_bytes());
        let DeserializationResult::Partial(legacy) = consume(&blob).expect("version 6") else {
            panic!("a version 6 compiled program must load as Partial");
        };
        assert!(legacy.needs_recompilation);
        assert_eq!(legacy.rego_v0, rego_v0);
        assert_eq!(legacy.entry_points, program.entry_points);
        assert_eq!(legacy.sources.len(), program.sources.len());
        for (kept, original) in legacy.sources.iter().zip(program.sources.iter()) {
            assert_eq!(kept.name, original.name);
            assert_eq!(kept.content, original.content);
        }

        // Recompiling from the retained sources gives a current program in which
        // `_ := <undefined>` fails the body.
        let mut engine = Engine::new();
        engine.set_rego_v0(legacy.rego_v0);
        for source in &legacy.sources {
            engine
                .add_policy(source.name.clone(), source.content.clone())
                .unwrap();
        }
        let compiled = engine
            .compile_with_entrypoint(&Rc::from(entry_point))
            .unwrap();
        let recompiled = Compiler::compile_from_policy(&compiled, &[entry_point]).unwrap();
        let DeserializationResult::Complete(current) =
            consume(&recompiled.serialize_binary().unwrap()).unwrap()
        else {
            panic!("a recompiled program must load as Complete");
        };
        let mut vm = RegoVM::new();
        vm.load_program(std::sync::Arc::new(current));
        vm.set_input(Value::from_json_str("{}").unwrap());
        assert_eq!(
            vm.execute_entry_point_by_name(entry_point).unwrap(),
            Value::from_json_str("\"d\"").unwrap()
        );
    }
}

#![cfg(all(feature = "mimalloc", feature = "allocator-memory-limits", not(miri)))]

#[cfg(feature = "rvm")]
use std::num::NonZeroU64;
#[cfg(feature = "rvm")]
use std::sync::{Arc, Barrier};
use std::sync::{Mutex, OnceLock};

use anyhow::Error;
use mimalloc::global_allocation_stats_snapshot;
#[cfg(feature = "rvm")]
use regorus::MemoryBudgetConfig;
use regorus::{set_global_memory_limit, Engine, LimitError, Value};

#[cfg(feature = "rvm")]
use regorus::languages::rego::compiler::Compiler;
#[cfg(feature = "rvm")]
use regorus::rvm::instructions::Instruction;
#[cfg(feature = "rvm")]
use regorus::rvm::program::Program;
#[cfg(feature = "rvm")]
use regorus::rvm::vm::{ExecutionMode, ExecutionState, RegoVM, VmError};
#[cfg(feature = "rvm")]
use regorus::Rc;

static LIMIT_LOCK: OnceLock<Mutex<()>> = OnceLock::new();

#[cfg(all(feature = "rvm", feature = "explanations"))]
#[derive(Default)]
struct InvocationTrace {
    starts: Vec<u64>,
    ends: Vec<u64>,
}

#[cfg(all(feature = "rvm", feature = "explanations"))]
struct InvocationRecorder(Arc<Mutex<InvocationTrace>>);

#[cfg(all(feature = "rvm", feature = "explanations"))]
impl regorus::explain::ExplanationRecorder for InvocationRecorder {
    fn call_start(
        &mut self,
        _: &regorus::explain::HookContext,
        event: &regorus::explain::CallStartEvent,
    ) {
        self.0
            .lock()
            .expect("trace lock")
            .starts
            .push(event.call_instance);
    }

    fn call_end(
        &mut self,
        context: &regorus::explain::HookContext,
        event: &regorus::explain::CallEndEvent<'_>,
    ) {
        assert!(event.result.is_none(), "outstanding invocation must abort");
        assert!(event.source.is_none());
        self.0
            .lock()
            .expect("trace lock")
            .ends
            .push(context.call_instance.expect("captured invocation"));
    }
}

#[cfg(all(feature = "rvm", feature = "explanations"))]
impl InvocationTrace {
    fn assert_aborted(&self) {
        assert!(!self.starts.is_empty());
        let mut started = self.starts.clone();
        let mut ended = self.ends.clone();
        started.sort_unstable();
        ended.sort_unstable();
        assert!(started.windows(2).all(|pair| pair[0] != pair[1]));
        assert_eq!(started, ended);
    }
}

struct LimitGuard {
    _guard: std::sync::MutexGuard<'static, ()>,
}

impl LimitGuard {
    fn lock() -> Self {
        let mutex = LIMIT_LOCK.get_or_init(|| Mutex::new(()));
        // A failed test must not poison the lock for every later test.
        let guard = mutex
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        // Start with no global limit while the caller prepares state.
        set_global_memory_limit(None);
        Self { _guard: guard }
    }

    fn set_below_current_usage(&mut self) {
        self.set_absolute_limit(1);
    }

    fn set_with_additional_budget(&mut self, budget: u64) {
        self.set_with_usage_limit(|usage| usage.saturating_add(budget));
    }

    fn set_absolute_limit(&mut self, limit: u64) {
        set_global_memory_limit(Some(limit));
    }

    fn disable_limit(&mut self) {
        set_global_memory_limit(None);
    }

    fn set_with_usage_limit<F>(&mut self, calc: F)
    where
        F: FnOnce(u64) -> u64,
    {
        let usage = global_allocation_stats_snapshot().allocated as u64;
        let limit = calc(usage);
        self.set_absolute_limit(limit);
    }
}

impl Drop for LimitGuard {
    fn drop(&mut self) {
        set_global_memory_limit(None);
    }
}

fn deep_array(depth: usize) -> Value {
    (0..depth).fold(Value::Null, |value, _| Value::from(vec![value]))
}

#[test]
#[cfg(feature = "rvm")]
fn program_depth_admission_retries_transient_memory_failure() {
    let mut limits = LimitGuard::lock();
    for depth in [32, 33] {
        let mut program = Program::new();
        program.instructions = vec![
            Instruction::LoadInput { dest: 0 },
            Instruction::Return { value: 0 },
        ];
        program.rule_tree = (0..depth).fold(Value::Null, |value, _| {
            Value::from(vec![value.clone(), value])
        });
        let program = Arc::new(program);

        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            let mut vm = RegoVM::new();
            vm.set_input(Value::from(7));
            vm.set_execution_mode(mode);
            limits.set_below_current_usage();
            vm.load_program(program.clone());
            assert!(matches!(
                vm.execute(),
                Err(VmError::MemoryLimitExceeded { limit: 1, .. })
            ));
            limits.disable_limit();

            for _ in 0..2 {
                let result = vm.execute();
                if depth == 32 {
                    assert_eq!(result.unwrap(), Value::from(7));
                } else {
                    assert!(
                        matches!(result, Err(VmError::RuleDataConflict { .. })),
                        "{mode:?}, depth {depth}: {result:?}"
                    );
                }
            }
            if depth == 32 {
                limits.set_below_current_usage();
                assert!(matches!(
                    vm.execute(),
                    Err(VmError::MemoryLimitExceeded { limit: 1, .. })
                ));
                limits.disable_limit();
                assert_eq!(vm.execute().unwrap(), Value::from(7));
            }
        }
    }
}

#[cfg(feature = "rvm")]
fn comparison_vm(mode: ExecutionMode, timed: bool, kind: u8) -> RegoVM {
    let mut program = Program::new();
    program.dispatch_window_size = 3;
    program.instructions = vec![
        Instruction::LoadInput { dest: 0 },
        Instruction::LoadData { dest: 1 },
        if kind != 0 {
            Instruction::Contains {
                dest: 2,
                collection: 0,
                value: 1,
            }
        } else {
            Instruction::Le {
                dest: 2,
                left: 0,
                right: 1,
            }
        },
        Instruction::Return { value: 2 },
    ];
    let mut vm = RegoVM::new();
    vm.load_program(Arc::new(program));
    vm.set_execution_mode(mode);
    let input = deep_array(4096);
    vm.set_input(match kind {
        0 => input,
        1 => Value::from(vec![input]),
        2 => regorus::value::Set::from_iter([input]).into_value(),
        _ => regorus::value::Object::from_iter([(Value::Null, input)]).into(),
    });
    vm.set_data(deep_array(4096)).unwrap();
    if timed {
        vm.set_execution_timer_config(Some(regorus::utils::limits::ExecutionTimerConfig {
            limit: std::time::Duration::from_secs(60),
            check_interval: std::num::NonZeroU32::new(8).unwrap(),
        }));
    }
    vm
}

#[cfg(feature = "rvm")]
#[test]
fn scalar_set_membership_preserves_results_under_memory_limits() {
    let mut guard = LimitGuard::lock();
    let collection = regorus::value::Set::from_iter((0..16384).map(Value::from).chain([
        Value::Null,
        Value::Bool(true),
        Value::from("member"),
        Value::Undefined,
        deep_array(4096),
    ]))
    .into_value();
    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for resumed in [false, true] {
            if resumed && mode == ExecutionMode::RunToCompletion {
                continue;
            }
            for global in [false, true] {
                for needle in [
                    Value::Null,
                    Value::Bool(false),
                    Value::Bool(true),
                    Value::from(16383),
                    Value::from(16384),
                    Value::from(1.0_f64),
                    Value::from("member"),
                    Value::from("missing"),
                    Value::Undefined,
                ] {
                    // Membership of an undefined value is undefined.
                    let expected = if needle == Value::Undefined {
                        Value::Undefined
                    } else {
                        Value::Bool(collection.as_set().unwrap().contains(&needle))
                    };
                    let mut vm = comparison_vm(mode, false, 2);
                    vm.set_input(collection.clone());
                    vm.set_data(needle).unwrap();
                    if !global {
                        vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                            limit: NonZeroU64::new(64 * 1024).unwrap(),
                        }));
                    }
                    if resumed {
                        vm.set_step_mode(true);
                        vm.execute().unwrap();
                        vm.set_step_mode(false);
                    }
                    if global {
                        guard.set_with_additional_budget(64 * 1024);
                    }
                    let result = if resumed {
                        vm.resume(None)
                    } else {
                        vm.execute()
                    };
                    guard.disable_limit();
                    assert_eq!(result.unwrap(), expected);
                }
            }
        }
    }
}

#[cfg(feature = "rvm")]
#[test]
fn comparison_scratch_respects_execution_budgets_with_and_without_timers() {
    let _guard = LimitGuard::lock();
    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for timed in [false, true] {
            for kind in 0..4 {
                let mut vm = comparison_vm(mode, timed, kind);
                vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                    limit: NonZeroU64::new(64 * 1024).unwrap(),
                }));
                let error = vm
                    .execute()
                    .expect_err("comparison scratch must be budgeted");
                assert!(
                    matches!(error, VmError::MemoryBudgetExceeded { pc: 2, .. }),
                    "{mode:?} timed={timed} kind={kind}: {error}"
                );
                assert!(matches!(vm.execution_state(), ExecutionState::Error { .. }));
                assert!(vm.get_registers().is_empty());
                vm.set_memory_budget_config(None);
                assert_eq!(vm.execute().unwrap(), Value::Bool(true));
            }
        }
    }
}

#[cfg(feature = "rvm")]
#[test]
fn resumed_comparison_scratch_respects_global_limits_and_releases_state() {
    let mut guard = LimitGuard::lock();
    for timed in [false, true] {
        for kind in 0..4 {
            let mut vm = comparison_vm(ExecutionMode::Suspendable, timed, kind);
            vm.set_step_mode(true);
            vm.execute().unwrap();
            vm.set_step_mode(false);
            guard.set_with_additional_budget(32 * 1024);
            let result = vm.resume(None);
            guard.disable_limit();
            let error = result.expect_err("scratch must be checked before it is freed");
            assert!(
                matches!(error, VmError::MemoryLimitExceeded { pc: 2, .. }),
                "{error}"
            );
            assert!(matches!(vm.execution_state(), ExecutionState::Error { .. }));
            assert!(vm.get_registers().is_empty());
            assert_eq!(vm.execute().unwrap(), Value::Bool(true));
        }
    }
}

#[test]
fn iterative_json_checks_global_limit_while_pretty_output_is_live() {
    let mut guard = LimitGuard::lock();
    let value = deep_array(1024);
    for value in [
        value.clone(),
        regorus::value::Set::from_iter([value.clone()]).into_value(),
        regorus::value::Object::from_iter([(value.clone(), Value::Null)]).into(),
        Value::from("x".repeat(1024 * 1024)),
    ] {
        guard.set_with_additional_budget(64 * 1024);
        let result = value.to_json_str();
        guard.disable_limit();
        let Err(error) = result else {
            panic!("pretty JSON must stop before producing megabytes");
        };
        assert!(
            matches!(
                error.downcast_ref::<LimitError>(),
                Some(LimitError::MemoryLimitExceeded { .. })
            ),
            "{error:?}"
        );
        assert!(!value.to_json_str().unwrap().is_empty());
    }
}

fn serialization_rule_variants(expression: &str) -> [String; 5] {
    [
        format!("p := {expression}"),
        format!("p := true if {{ not {expression} }}"),
        format!("default p := \"fallback\"\np := {expression}"),
        format!("p := value if {{ value := {expression} }} else := \"fallback\""),
        format!(
            "f(x) := {}\np := f(input)",
            expression.replace("input", "x")
        ),
    ]
}

fn assert_serialization_memory_error(expression: &str, input: &Value, guard: &mut LimitGuard) {
    for strict in [false, true] {
        for rule in serialization_rule_variants(expression) {
            let module = format!("package test\nhealthy := true\n{rule}");
            let mut engine = new_engine_with_module(&module);
            engine.set_strict_builtin_errors(strict);
            engine.set_input(input.clone());
            guard.set_with_additional_budget(64 * 1024);
            assert_eq!(
                engine.eval_rule("data.test.healthy".into()).unwrap(),
                Value::Bool(true)
            );
            let result = engine.eval_rule("data.test.p".into());
            guard.disable_limit();
            let error =
                result.expect_err("conversion exhaustion must not be successful policy data");
            assert_memory_limit_error(&error);
            engine.set_input(Value::Null);
            assert!(
                engine.eval_rule("data.test.p".into()).is_ok(),
                "{strict}: {rule}"
            );
        }
    }
    // The Rego compiler uses the registration cap as the exact arity of Azure
    // variadic builtins. Exercise format's actual-call-site RVM path separately.
    #[cfg(feature = "rvm")]
    if !expression.starts_with("azure.policy.fn.format(") {
        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            for strict in [false, true] {
                for rule in serialization_rule_variants(expression) {
                    let program = compile_memory_budget_module(
                        &format!("package test\n{rule}"),
                        "data.test.p",
                    );
                    let mut vm = RegoVM::new();
                    vm.load_program(program);
                    vm.set_execution_mode(mode);
                    vm.set_strict_builtin_errors(strict);
                    vm.set_input(input.clone());
                    guard.set_with_additional_budget(64 * 1024);
                    let result = vm.execute_entry_point_by_name("data.test.p");
                    guard.disable_limit();
                    assert!(
                        matches!(result, Err(VmError::MemoryLimitExceeded { .. })),
                        "{mode:?} {strict}: {rule}: {result:?}"
                    );
                    assert!(matches!(
                        vm.execution_state(),
                        ExecutionState::Error {
                            error: VmError::MemoryLimitExceeded { .. }
                        }
                    ));
                    assert!(vm.get_registers().is_empty());
                    vm.set_input(Value::Null);
                    assert!(vm.execute_entry_point_by_name("data.test.p").is_ok());
                }
            }
        }
    }
}

#[test]
fn function_with_replacements_preserve_memory_error_identity() {
    let mut guard = LimitGuard::lock();
    let input = Value::from(vec![Value::from("x".repeat(1024 * 1024))]);
    for strict in [false, true] {
        for rule in [
            "p := value if { value := f(0) with f as replacement }",
            "p := true if { not f(0) with f as replacement }",
            "default p := \"fallback\"\np := value if { value := f(0) with f as replacement }",
            "p := value if { value := f(0) with f as replacement } else := \"fallback\"",
            "h(x) := true if { true with upper as replacement }\nh(x) := true\np := h(input)",
            "h(x) := true if { true with upper as json.marshal(x) }\nh(x) := true\np := h(input)",
        ] {
            let mut engine = new_engine_with_module(&format!(
                "package test\nf(x) := true\nhealthy := f(1)\nreplacement := json.marshal(input)\n{rule}"
            ));
            engine.set_strict_builtin_errors(strict);
            engine.set_input(input.clone());
            assert_eq!(
                engine.eval_rule("data.test.healthy".into()).unwrap(),
                Value::Bool(true)
            );
            guard.set_with_additional_budget(64 * 1024);
            let result = engine.eval_rule("data.test.p".into());
            guard.disable_limit();
            assert_memory_limit_error(&result.unwrap_err());
            assert_eq!(
                engine.eval_rule("data.test.healthy".into()).unwrap(),
                Value::Bool(true)
            );
            engine.set_input(Value::Null);
            assert!(engine.eval_rule("data.test.p".into()).is_ok());
        }
    }
}

#[test]
fn non_string_object_key_serialization_preserves_memory_error_identity() {
    let mut guard = LimitGuard::lock();
    let key = Value::from(vec![Value::from("x".repeat(1024 * 1024))]);
    let object = regorus::value::Object::from_iter([(key, Value::Null)]).into();
    for input in [
        object,
        Value::from(vec![regorus::value::Object::from_iter([(
            Value::from(vec![Value::from("x".repeat(1024 * 1024))]),
            Value::Null,
        )])
        .into()]),
    ] {
        for expression in [
            "json.marshal(input)",
            "json.marshal_with_options(input, {})",
            r#"json.marshal_with_options(input, {"pretty": true})"#,
            #[cfg(feature = "yaml")]
            "yaml.marshal(input)",
        ] {
            assert_serialization_memory_error(expression, &input, &mut guard);
        }
    }
}

#[cfg(feature = "azure_policy")]
#[test]
fn semantic_container_formatting_preserves_memory_error_identity() {
    let mut guard = LimitGuard::lock();
    let input = Value::from(vec![Value::from("x".repeat(1024 * 1024))]);
    for expression in [
        "azure.policy.fn.string(input)",
        r#"azure.policy.fn.format("{0}", input)"#,
        r#"azure.policy.fn.join([input], ",")"#,
    ] {
        assert_serialization_memory_error(expression, &input, &mut guard);
    }
    #[cfg(feature = "rvm")]
    {
        use regorus::rvm::instructions::BuiltinCallParams;
        use regorus::rvm::program::BuiltinInfo;
        let mut program = Program::new();
        program.dispatch_window_size = 3;
        program.literals.push(Value::from("{0}"));
        let builtin_index = program.add_builtin_info(BuiltinInfo {
            name: "azure.policy.fn.format".into(),
            num_args: 2,
        });
        let params_index = program.add_builtin_call_params(BuiltinCallParams {
            dest: 2,
            builtin_index,
            num_args: 2,
            args: [1, 0, 0, 0, 0, 0, 0, 0],
        });
        program.instructions = vec![
            Instruction::LoadInput { dest: 0 },
            Instruction::Load {
                dest: 1,
                literal_idx: 0,
            },
            Instruction::BuiltinCall { params_index },
            Instruction::Return { value: 2 },
        ];
        program.initialize_resolved_builtins().unwrap();
        let program = Arc::new(program);
        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            for strict in [false, true] {
                let mut vm = RegoVM::new();
                vm.load_program(program.clone());
                vm.set_execution_mode(mode);
                vm.set_strict_builtin_errors(strict);
                vm.set_input(Value::Null);
                assert_eq!(vm.execute().unwrap(), Value::from(""));
                vm.set_input(input.clone());
                guard.set_with_additional_budget(64 * 1024);
                let result = vm.execute();
                guard.disable_limit();
                assert!(
                    matches!(result, Err(VmError::MemoryLimitExceeded { .. })),
                    "{result:?}"
                );
                assert!(matches!(vm.execution_state(), ExecutionState::Error { .. }));
                vm.set_input(Value::Null);
                assert_eq!(vm.execute().unwrap(), Value::from(""));
            }
        }
    }
}

#[test]
fn iterative_query_json_checks_memory_during_value_output() {
    let mut guard = LimitGuard::lock();
    let mut engine = Engine::new();
    engine.set_input(deep_array(512));
    for query in ["input", "x := input"] {
        let results = engine.eval_query(query.into(), false).unwrap();
        guard.set_with_additional_budget(64 * 1024);
        let result = results.to_json_str();
        guard.disable_limit();
        assert_memory_limit_error(&result.unwrap_err());
        assert!(!results.to_json_str().unwrap().is_empty());
    }
}

#[cfg(feature = "rvm")]
#[test]
fn iterative_ffi_json_checks_execution_budget_during_output() {
    let _guard = LimitGuard::lock();
    for (mode, resumed) in [
        (ExecutionMode::RunToCompletion, false),
        (ExecutionMode::Suspendable, false),
        (ExecutionMode::Suspendable, true),
    ] {
        std::thread::spawn(move || {
            let mut program = Program::new();
            program.instructions = vec![
                Instruction::LoadInput { dest: 0 },
                Instruction::Return { value: 0 },
            ];
            let mut vm = RegoVM::new();
            vm.load_program(Arc::new(program));
            vm.set_execution_mode(mode);
            vm.set_input(deep_array(1024));
            vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                limit: NonZeroU64::new(64 * 1024).unwrap(),
            }));
            if resumed {
                vm.set_step_mode(true);
                vm.execute().unwrap();
                vm.set_step_mode(false);
            }
            let before = mimalloc::current_thread_allocation_stats();
            let result = if resumed {
                vm.resume_to_c_string_for_ffi(|| Ok(None))
            } else {
                vm.execute_to_c_string_for_ffi()
            };
            let after = mimalloc::current_thread_allocation_stats();
            assert!(matches!(result, Err(VmError::MemoryBudgetExceeded { .. })));
            assert!(
                after.peak - before.allocated < 512 * 1024,
                "JSON output was built before checking the budget: {before:?} {after:?}"
            );
            assert!(matches!(vm.execution_state(), ExecutionState::Error { .. }));
            assert!(vm.get_registers().is_empty());
            vm.set_input(Value::Null);
            assert_eq!(
                vm.execute_to_c_string_for_ffi().unwrap().as_bytes(),
                b"null"
            );
        })
        .join()
        .unwrap();
    }
}

const SIMPLE_MODULE: &str = r#"
package limit

allow if {
    true
}
"#;

const LARGE_PARSE_MODULE: &str = r#"
package limit

large_array := json.unmarshal(data.limit.large_json)
"#;

const SPRINTF_QUOTE_MODULE: &str = r#"
package limit

quoted := sprintf("%q", [input])
"#;

const RANGE_STEP_MODULE: &str = r#"
package limit

result := numbers.range_step(0, input, 1)
"#;

const RANGE_MODULE: &str = r#"
package limit

result := numbers.range(0, input)
negated if {
    not numbers.range(0, input)
}
"#;

#[cfg(feature = "rvm")]
const SUSPENDABLE_HOST_AWAIT_MODULE: &str = r#"
package limit
import rego.v1

result := __builtin_host_await(input.value, "first")
"#;

#[cfg(feature = "rvm")]
const SUSPENDABLE_CHAINED_HOST_AWAIT_MODULE: &str = r#"
package limit
import rego.v1

result := __builtin_host_await(
    __builtin_host_await(input.value, "first"),
    "second"
)
"#;

#[cfg(feature = "rvm")]
const SUSPENDABLE_RESUME_BUDGET_MODULE: &str = r#"
package limit
import rego.v1

result := count(__builtin_host_await([
    __builtin_host_await(input.value, "first"),
    json.unmarshal(data.limit.large_json)
], "second"))
"#;

#[cfg(feature = "rvm")]
const TIGHT_MEMORY_BUDGET_BYTES: u64 = 64 * 1024;

#[cfg(feature = "rvm")]
const RELAXED_MEMORY_BUDGET_BYTES: u64 = 256 * 1024 * 1024;

#[cfg(feature = "jsonpatch")]
const JSON_PATCH_MODULE: &str = r#"
package limit

patched := json.patch(input, [{"op": "add", "path": "/-", "value": 0}])
"#;

fn assert_memory_limit_error(err: &Error) {
    match err.downcast_ref::<LimitError>() {
        Some(LimitError::MemoryLimitExceeded { .. }) => {}
        Some(other) => panic!("unexpected limit error variant: {other:?}"),
        None => panic!("expected memory limit error, got: {err}"),
    }
}

fn large_json_data(elements: usize) -> Value {
    let mut payload = String::with_capacity(elements * 6);
    payload.push('[');
    for i in 0..elements {
        if i > 0 {
            payload.push(',');
        }
        payload.push_str(&i.to_string());
    }
    payload.push(']');

    let json = serde_json::json!({
        "limit": {
            "large_json": payload,
        }
    });

    Value::from_json_str(&json.to_string()).expect("valid JSON")
}

fn new_engine_with_module(module: &str) -> Engine {
    let mut engine = Engine::new();
    engine
        .add_policy("limit.rego".to_string(), module.to_string())
        .expect("add policy");
    engine
}

const RULE_CLAUSE_COUNT: usize = 64;
const DEEP_PACKAGE_COMPONENT_COUNT: usize = 32;

fn repeated_clause_policy() -> (String, String) {
    let package = (0..DEEP_PACKAGE_COMPONENT_COUNT)
        .map(|index| format!("package_component_{index:02}_long"))
        .collect::<Vec<_>>()
        .join(".");
    let mut module = format!("package {package}\n\n");
    for value in 0..RULE_CLAUSE_COUNT {
        module.push_str(&format!("items contains {value} if {{ true }}\n"));
    }

    (module, format!("data.{package}.items"))
}

fn assert_repeated_clause_set(value: Value) {
    match value {
        Value::Set(values) => assert_eq!(values.len(), RULE_CLAUSE_COUNT),
        other => panic!("expected set with {RULE_CLAUSE_COUNT} values, got {other:?}"),
    }
}

#[test]
fn interpreter_rule_registration_checks_memory_and_can_retry() {
    let mut guard = LimitGuard::lock();
    let (module, entrypoint) = repeated_clause_policy();
    let mut engine = Engine::new();
    engine
        .add_policy("many-clauses.rego".to_string(), module)
        .expect("add many-clause policy");
    let entrypoint: regorus::Rc<str> = entrypoint.into();

    for _ in 0..2 {
        guard.set_with_additional_budget(8 * 1024);
        let err = match engine.compile_with_entrypoint(&entrypoint) {
            Ok(_) => panic!("expected rule registration to hit the memory limit"),
            Err(err) => err,
        };
        assert_memory_limit_error(&err);
    }

    guard.disable_limit();
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("retry compilation with a relaxed memory limit");
    let registered_rules = compiled
        .get_rules()
        .get(entrypoint.as_ref())
        .expect("deep entrypoint rules are registered after retry");
    assert_eq!(registered_rules.len(), RULE_CLAUSE_COUNT);
    assert_repeated_clause_set(
        compiled
            .eval_with_input(Value::Undefined)
            .expect("evaluate compiled policy after retry"),
    );
    assert_repeated_clause_set(
        engine
            .eval_rule(entrypoint.to_string())
            .expect("reuse engine after registration retry"),
    );
}

#[test]
fn interpreter_indexed_default_registration_can_retry_after_memory_limit() {
    let mut guard = LimitGuard::lock();
    let (mut module, entrypoint) = repeated_clause_policy();
    let package_end = module.find("\n\n").expect("package declaration") + 2;
    module.insert_str(package_end, "default indexed[true] = \"bool_true\"\n\n");
    let default_entrypoint = format!(
        "{}.indexed",
        entrypoint
            .strip_suffix(".items")
            .expect("entrypoint ends with items")
    );
    let mut engine = Engine::new();
    engine
        .add_policy("many-clauses.rego".to_string(), module)
        .expect("add many-clause policy with indexed default");
    let entrypoint: regorus::Rc<str> = entrypoint.into();
    let retained = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy before constrained re-preparation");
    engine.clear_data();

    for _ in 0..2 {
        guard.set_with_additional_budget(16 * 1024);
        let err = match engine.compile_with_entrypoint(&entrypoint) {
            Ok(_) => panic!("expected indexed default registration to hit the memory limit"),
            Err(err) => err,
        };
        assert_memory_limit_error(&err);
    }

    guard.disable_limit();
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("retry indexed default registration with a relaxed memory limit");
    let registered_rules = compiled
        .get_rules()
        .get(entrypoint.as_ref())
        .expect("deep entrypoint rules are registered after retry");
    assert_eq!(registered_rules.len(), RULE_CLAUSE_COUNT);
    assert_repeated_clause_set(
        retained
            .eval_with_input(Value::Undefined)
            .expect("retained compiled policy remains usable after retry"),
    );
    assert_repeated_clause_set(
        compiled
            .eval_with_input(Value::Undefined)
            .expect("evaluate compiled policy after retry"),
    );
    let default_result = engine
        .eval_rule(default_entrypoint)
        .expect("evaluate indexed default after retry");
    assert_eq!(default_result[&Value::Bool(true)], Value::from("bool_true"));
}

#[test]
fn interpreter_compile_checks_memory_before_publishing_cow_clone() {
    let mut guard = LimitGuard::lock();
    let (module, entrypoint) = repeated_clause_policy();
    let mut engine = Engine::new();
    engine
        .add_policy("many-clauses.rego".to_string(), module)
        .expect("add many-clause policy");
    let entrypoint: regorus::Rc<str> = entrypoint.into();
    let first_compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile first policy");

    let baseline = global_allocation_stats_snapshot().allocated as u64;
    guard.set_absolute_limit(baseline.saturating_add(16 * 1024));
    let err = match engine.compile_with_entrypoint(&entrypoint) {
        Ok(_) => panic!("expected recompilation clone to exceed the memory limit"),
        Err(err) => err,
    };
    assert_memory_limit_error(&err);

    guard.disable_limit();
    assert_repeated_clause_set(
        first_compiled
            .eval_with_input(Value::Undefined)
            .expect("first compiled policy remains usable"),
    );
    assert_repeated_clause_set(
        engine
            .eval_rule(entrypoint.to_string())
            .expect("engine remains usable after failed recompilation"),
    );
}

#[test]
fn late_rego_v1_import_reparse_releases_first_pass() {
    let mut guard = LimitGuard::lock();
    let rules: String = (0..4000)
        .map(|i| format!("rule_{i} := {{\"index\": {i}, \"values\": [{i}, \"value_{i}\"]}}\n"))
        .collect();

    // Memory held by a module parsed in a single pass.
    regorus::flush_thread_memory_counters();
    let before = global_allocation_stats_snapshot().allocated as u64;
    let mut engine = Engine::new();
    engine
        .add_policy(
            "early.rego".to_string(),
            format!("package limit\nimport rego.v1\n{rules}"),
        )
        .expect("add module with early rego.v1 import");
    regorus::flush_thread_memory_counters();
    let single_pass = (global_allocation_stats_snapshot().allocated as u64).saturating_sub(before);
    drop(engine);

    // A late `import rego.v1` in v0 mode reparses the module; the discarded
    // first pass must not stay alive during the reparse.
    let late = format!("package limit\n{rules}import rego.v1\n");
    let mut engine = Engine::new();
    engine.set_rego_v0(true);
    regorus::flush_thread_memory_counters();
    guard.set_with_additional_budget(single_pass.saturating_add(single_pass / 2));
    let result = engine.add_policy("late.rego".to_string(), late);
    guard.disable_limit();
    result.expect("reparse fits in the budget of a single pass");
    assert_eq!(
        engine
            .eval_rule("data.limit.rule_3999".to_string())
            .expect("evaluate reparsed module")["index"],
        Value::from(3999)
    );
}

#[cfg(feature = "rvm")]
fn memory_budget(limit: u64) -> MemoryBudgetConfig {
    MemoryBudgetConfig {
        limit: NonZeroU64::new(limit).expect("non-zero budget"),
    }
}

#[cfg(feature = "rvm")]
fn compile_memory_budget_module(module: &str, entrypoint: &str) -> Arc<Program> {
    let mut engine = new_engine_with_module(module);
    let entrypoint = Rc::from(entrypoint);
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()]).expect("compile VM program")
}

#[test]
fn interpreter_memory_limit_on_entry() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SIMPLE_MODULE);
    guard.set_below_current_usage();
    let err = engine
        .eval_query("data.limit.allow".to_string(), false)
        .expect_err("expected interpreter memory limit error");
    assert_memory_limit_error(&err);
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_limit_on_entry() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SIMPLE_MODULE);
    let entrypoint = Rc::from("data.limit.allow");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let mut vm = RegoVM::new();
    vm.load_program(program.clone());
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::Undefined);

    guard.set_below_current_usage();
    match vm.execute() {
        Err(VmError::MemoryLimitExceeded { .. }) => {}
        Err(other) => panic!("expected VM memory limit error, got {other}"),
        Ok(value) => panic!("expected VM memory limit error, got value {value:?}"),
    }
}

#[cfg(feature = "rvm")]
#[test]
fn vm_global_memory_limit_is_enforced_before_short_initial_dispatches() {
    #[derive(Clone, Copy)]
    enum EntryPoint {
        Default,
        Named,
        Indexed,
    }

    let mut guard = LimitGuard::lock();
    let mut program = Program::new();
    program.add_instruction(Instruction::LoadTrue { dest: 0 }, None);
    program.add_instruction(Instruction::Return { value: 0 }, None);
    program.add_entry_point(String::from("entry"), 0);
    let program = Arc::new(program);

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for entry_point in [EntryPoint::Default, EntryPoint::Named, EntryPoint::Indexed] {
            let mut vm = RegoVM::new();
            vm.set_execution_mode(mode);
            vm.load_program(program.clone());

            regorus::flush_thread_memory_counters();
            regorus::utils::limits::check_memory_limit_if_needed()
                .expect("disabled global limit resets this thread's check state");
            guard.set_absolute_limit(1);

            let execute = |vm: &mut RegoVM| match entry_point {
                EntryPoint::Default => vm.execute(),
                EntryPoint::Named => vm.execute_entry_point_by_name("entry"),
                EntryPoint::Indexed => vm.execute_entry_point_by_index(0),
            };

            match execute(&mut vm) {
                Err(VmError::MemoryLimitExceeded { limit: 1, .. }) => {}
                Err(other) => panic!("expected VM memory limit error, got {other}"),
                Ok(value) => panic!("expected VM memory limit error, got value {value:?}"),
            }
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::MemoryLimitExceeded { limit: 1, .. }
                }
            ));
            assert_eq!(vm.get_pc(), 0);
            assert!(vm.get_registers().is_empty());

            guard.disable_limit();
            regorus::flush_thread_memory_counters();
            regorus::utils::limits::check_memory_limit_if_needed()
                .expect("disabled global limit resets this thread's check state");
            assert_eq!(
                execute(&mut vm).expect("same VM succeeds after raising the limit"),
                Value::Bool(true)
            );
        }
    }
}

#[test]
fn interpreter_memory_limit_during_large_allocation() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    let large_data = large_json_data(200_000);
    engine.add_data(large_data).expect("add large JSON data");

    guard.set_with_additional_budget(0);
    let err = engine
        .eval_rule("data.limit.large_array".to_string())
        .expect_err("expected interpreter memory limit error while parsing");
    assert_memory_limit_error(&err);
}

#[test]
fn sprintf_quote_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SPRINTF_QUOTE_MODULE);
    engine.set_input(Value::String("\0".repeat(100_000).into()));

    // Quoting expands every NUL byte to four output bytes. Leave enough room
    // to enter the builtin, but not enough to finish materializing the result.
    guard.set_with_additional_budget(64 * 1024);
    let err = engine
        .eval_rule("data.limit.quoted".to_string())
        .expect_err("expected sprintf quoting to hit the memory limit");
    assert_memory_limit_error(&err);
}

#[test]
fn sprintf_nested_quote_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SPRINTF_QUOTE_MODULE);
    engine.set_input(Value::from(vec![Value::String(
        "\0".repeat(100_000).into(),
    )]));
    guard.set_with_additional_budget(64 * 1024);
    let err = engine
        .eval_rule("data.limit.quoted".to_string())
        .expect_err("nested quoting must respect the limit");
    assert_memory_limit_error(&err);
}

#[test]
fn sprintf_bigint_checks_memory_before_decimal_conversion() {
    assert_sprintf_bigint_peak_memory(false, 1_000_000, 16 * 1024, 0, 48 * 1024, ("", ""));
}

#[test]
fn sprintf_nested_bigint_checks_memory_before_decimal_conversion() {
    assert_sprintf_bigint_peak_memory(true, 1_000_000, 16 * 1024, 0, 48 * 1024, ("", ""));
}

#[test]
fn sprintf_bigint_checks_binary_workspace_before_allocating() {
    assert_sprintf_bigint_peak_memory(false, 100_000, 40 * 1024, 24 * 1024, 48 * 1024, ("", ""));
}

#[test]
fn sprintf_nested_bigint_checks_second_quoting_allocation() {
    assert_sprintf_bigint_peak_memory(true, 100_000, 48 * 1024, 40 * 1024, 64 * 1024, ("", ""));
}

#[test]
fn sprintf_bigint_checks_escaped_percent_growth() {
    assert_sprintf_bigint_peak_memory(false, 100_000, 48 * 1024, 40 * 1024, 52 * 1024, ("%%", ""));
}

#[test]
fn sprintf_bigint_checks_following_diagnostic_growth() {
    for suffix in [
        ("%q", ", 1.5"),
        ("%*q", ", true, \"x\""),
        ("%.*q", ", true, \"x\""),
        ("%[0]q", ""),
    ] {
        assert_sprintf_bigint_peak_memory(false, 100_000, 48 * 1024, 40 * 1024, 52 * 1024, suffix);
    }
}

fn assert_sprintf_bigint_peak_memory(
    nested: bool,
    bits: u32,
    budget: u64,
    minimum_peak: i64,
    maximum_peak: i64,
    suffix: (&'static str, &'static str),
) {
    for negative in [false, true] {
        std::thread::spawn(move || {
            let mut guard = LimitGuard::lock();
            let (format_suffix, args_suffix) = suffix;
            let module = format!(
                "package limit\nquoted := sprintf(\"%q{format_suffix}\", [input{args_suffix}])"
            );
            let mut engine = new_engine_with_module(&module);
            engine.set_input(Value::from(1));
            engine.eval_rule("data.limit.quoted".to_string()).unwrap();
            // A shift creates a compact binary magnitude without first building
            // a decimal string, keeping the setup peak below the tested limit.
            let sign = if negative { "-1" } else { "1" };
            let result = engine
                .eval_query(format!("bits.lsh({sign}, {bits})"), false)
                .unwrap();
            let value = result.result[0].expressions[0].value.clone();
            drop(result);
            engine.set_input(if nested {
                Value::from(vec![value])
            } else {
                value
            });

            let before = mimalloc::current_thread_allocation_stats();
            assert!(
                before.peak - before.allocated < maximum_peak,
                "setup must not hide the formatting peak: {before:?}"
            );
            guard.set_with_additional_budget(budget);
            let err = engine
                .eval_rule("data.limit.quoted".to_string())
                .expect_err("BigInt formatting must respect the limit");
            let after = mimalloc::current_thread_allocation_stats();
            guard.disable_limit();
            assert_memory_limit_error(&err);
            let peak = after.peak - before.allocated;
            assert!(
                peak >= minimum_peak && peak < maximum_peak,
                "unexpected BigInt formatting peak: nested={nested}, negative={negative}, \
                 budget={budget}, before={before:?}, after={after:?}"
            );
        })
        .join()
        .expect("BigInt memory test thread");
    }
}

#[test]
#[cfg(feature = "rvm")]
fn sprintf_bigint_vm_checks_memory_before_decimal_conversion() {
    for nested in [false, true] {
        std::thread::spawn(move || {
            let mut guard = LimitGuard::lock();
            let mut engine = Engine::new();
            let result = engine
                .eval_query("bits.lsh(1, 1000000)".to_string(), false)
                .unwrap();
            let value = result.result[0].expressions[0].value.clone();
            drop(result);
            let program = compile_memory_budget_module(SPRINTF_QUOTE_MODULE, "data.limit.quoted");
            let mut vm = RegoVM::new();
            vm.load_program(program);
            vm.set_input(Value::from(18446744073709551616u128));
            let expected = Value::from("%!q(big.Int=18446744073709551616)");
            guard.set_with_additional_budget(256 * 1024);
            assert_eq!(vm.execute().unwrap(), expected);
            guard.disable_limit();
            vm.set_input(if nested { Value::from(vec![value]) } else { value });

            let before = mimalloc::current_thread_allocation_stats();
            assert!(before.peak - before.allocated < 96 * 1024,
                "setup must not hide the VM formatting peak: {before:?}");
            guard.set_with_additional_budget(16 * 1024);
            let result = vm.execute();
            let after = mimalloc::current_thread_allocation_stats();
            guard.disable_limit();
            assert!(matches!(result, Err(VmError::MemoryLimitExceeded { .. })),
                "VM must preserve the typed memory-limit error");
            assert!(after.peak - before.allocated < 96 * 1024,
                "VM BigInt formatting exceeded its peak allowance: before={before:?}, after={after:?}");
        }).join().expect("VM BigInt memory test thread");
    }
}

#[test]
fn sprintf_bigint_preserves_output_with_an_active_memory_limit() {
    let mut guard = LimitGuard::lock();
    let cases = [
        (
            r#"sprintf("%q", [18446744073709551616])"#,
            "%!q(big.Int=18446744073709551616)",
        ),
        (
            r#"sprintf("%q", [-18446744073709551616])"#,
            "%!q(big.Int=-18446744073709551616)",
        ),
        (
            r#"sprintf("%q", [1000000000000000000000000000000000001])"#,
            "%!q(big.Int=1000000000000000000000000000000000001)",
        ),
        (
            r#"sprintf("%q", [[18446744073709551616, null, true]])"#,
            "\"[18446744073709551616, null, true]\"",
        ),
        (
            r#"sprintf("%q", [{18446744073709551616: -18446744073709551616}])"#,
            "\"{18446744073709551616: -18446744073709551616}\"",
        ),
        (
            r#"sprintf("%q", [{18446744073709551616}])"#,
            "\"{18446744073709551616}\"",
        ),
        (
            r#"sprintf("%#q", [[-18446744073709551616]])"#,
            "`[-18446744073709551616]`",
        ),
        (r#"sprintf("%.3q", [[18446744073709551616]])"#, "\"[18\""),
        (
            r#"sprintf("λ:%q:%q:end", [18446744073709551616, -18446744073709551616])"#,
            "λ:%!q(big.Int=18446744073709551616):%!q(big.Int=-18446744073709551616):end",
        ),
        (
            r#"sprintf("%q", [[18446744073709551616, "λ😀\n"]])"#,
            "\"[18446744073709551616, \\\"λ😀\\\\n\\\"]\"",
        ),
    ];
    for (query, expected) in cases {
        let mut engine = new_engine_with_module(&format!("package limit\nquoted := {query}"));
        // Compile and warm the same policy before enabling the memory ceiling.
        let unlimited = engine.eval_rule("data.limit.quoted".to_string()).unwrap();
        assert_eq!(unlimited.as_string().unwrap().as_ref(), expected);
        guard.set_with_additional_budget(256 * 1024);
        let limited = engine.eval_rule("data.limit.quoted".to_string()).unwrap();
        guard.disable_limit();
        assert_eq!(limited, unlimited, "{query}");
    }
}

#[test]
fn sprintf_bigint_large_conversion_matches_unlimited_output() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SPRINTF_QUOTE_MODULE);
    // Exercise a complete conversion of more than 100,000 decimal digits,
    // rather than just the early rejection path for an oversized operand.
    let result = engine
        .eval_query("bits.lsh(1, 332192)".to_string(), false)
        .unwrap();
    engine.set_input(result.result[0].expressions[0].value.clone());
    drop(result);
    let unlimited = engine.eval_rule("data.limit.quoted".to_string()).unwrap();
    guard.set_with_additional_budget(2 * 1024 * 1024);
    let limited = engine.eval_rule("data.limit.quoted".to_string()).unwrap();
    guard.disable_limit();
    assert_eq!(limited, unlimited);
}

#[test]
fn sprintf_float_precision_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(
        r#"package limit
        quoted := sprintf("%#.60000q", [input])"#,
    );
    engine.set_input(Value::from(1.5));
    guard.set_with_additional_budget(16 * 1024);
    let err = engine
        .eval_rule("data.limit.quoted".to_string())
        .expect_err("float formatting must respect the limit");
    assert_memory_limit_error(&err);
}

#[test]
fn sprintf_float_precision_checks_memory_during_formatting() {
    std::thread::spawn(|| {
        let mut guard = LimitGuard::lock();
        let mut engine = new_engine_with_module(r#"package limit
            quoted := sprintf("%#.60000q", [input])"#);
        engine.set_input(Value::from(1.5));
        let before = mimalloc::current_thread_allocation_stats();
        guard.set_with_additional_budget(16 * 1024);
        let err = engine.eval_rule("data.limit.quoted".to_string())
            .expect_err("float formatting must respect the limit");
        assert_memory_limit_error(&err);
        let after = mimalloc::current_thread_allocation_stats();
        assert!(after.peak - before.allocated < 48 * 1024,
            "large formatting allocation occurred before the limit check: before={before:?}, after={after:?}");
    }).join().expect("memory test thread");
}

#[test]
fn range_interpreter_preserves_memory_errors() {
    let mut guard = LimitGuard::lock();
    for strict in [false, true] {
        for rule in ["data.limit.result", "data.limit.negated"] {
            let mut engine = new_engine_with_module(RANGE_MODULE);
            engine.set_strict_builtin_errors(strict);
            for endpoint in [
                Value::from(isize::MAX as i64),
                Value::from(isize::MIN as i64),
                Value::from(1u64 << 63),
                Value::from(1u64 << 32),
                Value::from(-(1i128 << 64)),
            ] {
                engine.set_input(endpoint);
                guard.set_with_additional_budget(64 * 1024);
                let error = engine
                    .eval_rule(rule.to_string())
                    .expect_err("range evaluation must preserve the memory error");
                guard.disable_limit();
                assert_memory_limit_error(&error);
            }

            engine.set_input(Value::from(3));
            guard.set_with_additional_budget(64 * 1024);
            let value = engine
                .eval_rule(rule.to_string())
                .expect("reuse engine with a small range");
            guard.disable_limit();
            let expected = if rule == "data.limit.result" {
                Value::from((0..=3).map(Value::from).collect::<Vec<_>>())
            } else {
                Value::Undefined
            };
            assert_eq!(value, expected);
        }
    }
}

#[cfg(feature = "rvm")]
#[test]
fn range_vm_preserves_memory_errors() {
    let mut guard = LimitGuard::lock();
    for strict in [false, true] {
        for rule in ["data.limit.result", "data.limit.negated"] {
            let mut engine = new_engine_with_module(RANGE_MODULE);
            let entrypoint = Rc::from(rule);
            let compiled = engine
                .compile_with_entrypoint(&entrypoint)
                .expect("compile range policy");
            let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
                .expect("compile range VM program");
            let mut vm = RegoVM::new();
            vm.load_program(program);
            vm.set_strict_builtin_errors(strict);
            for endpoint in [
                Value::from(isize::MAX as i64),
                Value::from(isize::MIN as i64),
                Value::from(1u64 << 63),
                Value::from(1u64 << 32),
                Value::from(-(1i128 << 64)),
            ] {
                vm.set_input(endpoint);
                guard.set_with_additional_budget(64 * 1024);
                let result = vm.execute();
                guard.disable_limit();
                assert!(
                    matches!(result, Err(VmError::MemoryLimitExceeded { .. })),
                    "range evaluation must preserve the VM memory error: {result:?}"
                );
            }

            vm.set_input(Value::from(3));
            guard.set_with_additional_budget(64 * 1024);
            let value = vm.execute().expect("reuse VM with a small range");
            guard.disable_limit();
            let expected = if rule == "data.limit.result" {
                Value::from((0..=3).map(Value::from).collect::<Vec<_>>())
            } else {
                Value::Undefined
            };
            assert_eq!(value, expected);
        }
    }
}

#[test]
fn range_step_interpreter_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(RANGE_STEP_MODULE);
    engine.set_input(Value::from(3));
    guard.set_with_additional_budget(64 * 1024);
    assert_eq!(
        engine
            .eval_rule("data.limit.result".to_string())
            .expect("small stepped range fits the budget"),
        Value::from((0..=3).map(Value::from).collect::<Vec<_>>()),
    );

    guard.disable_limit();
    engine.set_input(Value::from(i64::MAX));
    guard.set_with_additional_budget(64 * 1024);
    let err = engine
        .eval_rule("data.limit.result".to_string())
        .expect_err("huge stepped range must hit the memory limit");
    assert_memory_limit_error(&err);
}

#[cfg(feature = "rvm")]
#[test]
fn range_step_vm_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(RANGE_STEP_MODULE);
    let entrypoint = Rc::from("data.limit.result");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile stepped range policy");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile stepped range VM program");
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_input(Value::from(3));
    guard.set_with_additional_budget(64 * 1024);
    assert_eq!(
        vm.execute().expect("small stepped range fits the budget"),
        Value::from((0..=3).map(Value::from).collect::<Vec<_>>()),
    );

    guard.disable_limit();
    vm.set_input(Value::from(i64::MAX));
    guard.set_with_additional_budget(64 * 1024);
    match vm.execute() {
        Err(VmError::MemoryLimitExceeded { .. }) => {}
        Err(other) => panic!("expected stepped range VM memory limit error, got {other}"),
        Ok(value) => panic!("expected stepped range VM memory limit error, got {value:?}"),
    }
}

#[cfg(feature = "jsonpatch")]
#[test]
fn json_patch_propagates_memory_limit_errors() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(JSON_PATCH_MODULE);
    let input = Value::from((0..50_000).map(Value::from).collect::<Vec<_>>());
    engine.set_input(input);

    // Entry checks require no meaningful allocation. This budget lets
    // evaluation enter the builtin, then forces the edit-tree construction
    // to trip the allocator limit. The builtin must propagate LimitError,
    // never translate it to Undefined as it does malformed patches.
    guard.set_with_additional_budget(64 * 1024);
    let err = engine
        .eval_rule("data.limit.patched".to_string())
        .expect_err("expected json.patch edit-tree allocation to hit the memory limit");
    assert_memory_limit_error(&err);
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_limit_during_large_allocation() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    let large_data = large_json_data(200_000);
    engine.add_data(large_data).expect("add large JSON data");

    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::Undefined);

    guard.set_with_additional_budget(0);
    match vm.execute() {
        Err(VmError::MemoryLimitExceeded { .. }) => {}
        Err(other) => panic!("expected VM memory limit error, got {other}"),
        Ok(value) => panic!("expected VM memory limit error, got value {value:?}"),
    }
}

/// On the `allocator-memory-limits` build, an `add_data` whose merge trips the memory limit
/// mid-way must leave the data document unchanged — no partial insertions may leak. Atomicity
/// here relies on the candidate-copy commit (`check_mergeable` models conflicts, not limits).
#[test]
fn add_data_memory_limit_partial_merge_is_atomic() {
    let mut guard = LimitGuard::lock();
    let mut engine = Engine::new();

    // Seed existing data while the limit is relaxed.
    engine
        .add_data(Value::from_json_str(r#"{ "a": { "existing": 1 } }"#).expect("valid JSON"))
        .expect("seed add_data");

    // Merge `{ "a": { "k0": 0, ... } }` into `a` as pure insertions. The count is sized to
    // beat the limit check's throttling — a check only fires every MEMORY_CHECK_STRIDE (16)
    // insertions or per MEMORY_CHECK_DELTA_BYTES (32 KiB), and mimalloc's usage snapshot lags
    // small allocations — so the trip lands mid-merge rather than after it completes.
    let elements = 20_000;
    let mut payload = String::with_capacity(elements * 16);
    payload.push_str("{\"a\":{");
    for i in 0..elements {
        if i > 0 {
            payload.push(',');
        }
        payload.push_str("\"k");
        payload.push_str(&i.to_string());
        payload.push_str("\":");
        payload.push_str(&i.to_string());
    }
    payload.push_str("}}");
    let big = Value::from_json_str(&payload).expect("valid JSON");

    // What the engine must still hold if the add is rejected.
    let pristine = Value::from_json_str(r#"{ "a": { "existing": 1 } }"#).expect("valid JSON");

    // Budget 0: the merge's insertions trip the limit mid-way.
    guard.set_with_additional_budget(0);

    let err = engine
        .add_data(big)
        .expect_err("expected memory limit error during add_data merge");
    assert_memory_limit_error(&err);

    // Atomicity: the rejected add must leave data untouched — no `k*` keys leaked.
    assert_eq!(engine.get_data(), pristine);
}

/// Companion for the candidate-copy build: a *conflict* must also be atomic (the candidate is
/// discarded before commit). Default-build conflict atomicity is covered in
/// `src/tests/interpreter/mod.rs`; this exercises the distinct candidate-copy branch.
#[test]
fn add_data_conflict_is_atomic_on_allocator_build() {
    // Hold the lock (no budget set) so the conflict — not a limit — is the sole failure.
    let _guard = LimitGuard::lock();
    let mut engine = Engine::new();

    engine
        .add_data(Value::from_json_str(r#"{ "a": { "z": 1 } }"#).expect("valid JSON"))
        .expect("seed add_data");

    // `m` sorts before `z`, so a naive in-place merge inserts `m` then hits the `z` conflict
    // (1 vs 3). The whole call must be rejected with `m` left out.
    assert!(engine
        .add_data(Value::from_json_str(r#"{ "a": { "m": 2, "z": 3 } }"#).expect("valid JSON"))
        .is_err());

    assert_eq!(
        engine.get_data(),
        Value::from_json_str(r#"{ "a": { "z": 1 } }"#).expect("valid JSON")
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_is_enforced_per_execution() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    let large_data = large_json_data(200_000);
    engine.add_data(large_data).expect("add large JSON data");

    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let instruction_count = program.instructions.len();

    let mut relaxed_vm = RegoVM::new();
    relaxed_vm.load_program(program.clone());
    relaxed_vm
        .set_data(engine.get_data())
        .expect("set relaxed data");
    relaxed_vm.set_input(Value::Undefined);
    relaxed_vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));
    match relaxed_vm
        .execute_entry_point_by_name(entrypoint.as_ref())
        .expect("relaxed execution")
    {
        Value::Array(values) => assert_eq!(values.len(), 200_000),
        value => panic!("expected large array, got {value:?}"),
    }

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(engine.get_data())
        .expect("set constrained data");
    vm.set_input(Value::Undefined);
    vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));

    match vm.execute_entry_point_by_name(entrypoint.as_ref()) {
        Err(VmError::MemoryBudgetExceeded { usage, budget, pc }) => {
            assert!(usage > budget);
            assert_eq!(budget, TIGHT_MEMORY_BUDGET_BYTES);
            assert!(pc < instruction_count);
        }
        Err(other) => panic!("expected VM memory budget error, got {other}"),
        Ok(value) => panic!("expected VM memory budget error, got value {value:?}"),
    }

    vm.set_memory_budget_config(None);
    assert!(matches!(
        vm.execute_entry_point_by_name(entrypoint.as_ref())
            .expect("execution after clearing budget"),
        Value::Array(_)
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_does_not_mask_global_limit() {
    let mut guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    engine
        .add_data(large_json_data(200_000))
        .expect("add large JSON data");
    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::Undefined);
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));
    guard.set_below_current_usage();

    assert!(matches!(
        vm.execute_entry_point_by_name(entrypoint.as_ref()),
        Err(VmError::MemoryLimitExceeded { .. })
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_is_enforced_for_named_and_indexed_entry_points() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    engine
        .add_data(large_json_data(200_000))
        .expect("add large JSON data");
    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    for execute_by_name in [true, false] {
        let mut vm = RegoVM::new();
        vm.load_program(program.clone());
        vm.set_data(engine.get_data()).expect("set data");
        vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));

        for _ in 0..2 {
            let result = if execute_by_name {
                vm.execute_entry_point_by_name(entrypoint.as_ref())
            } else {
                vm.execute_entry_point_by_index(0)
            };
            assert!(matches!(result, Err(VmError::MemoryBudgetExceeded { .. })));
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::MemoryBudgetExceeded { .. }
                }
            ));
        }
    }
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_is_fresh_for_each_execution() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SIMPLE_MODULE);
    let entrypoint = Rc::from("data.limit.allow");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::Undefined);
    vm.set_memory_budget_config(Some(memory_budget(1024 * 1024)));

    assert_eq!(vm.execute().expect("first execution"), Value::Bool(true));

    let allocation_between_executions = vec![0_u8; 4 * 1024 * 1024];
    core::hint::black_box(&allocation_between_executions);

    assert_eq!(vm.execute().expect("second execution"), Value::Bool(true));
    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.allow")
            .expect("named entry point"),
        Value::Bool(true)
    );
    assert_eq!(
        vm.execute_entry_point_by_index(0)
            .expect("indexed entry point"),
        Value::Bool(true)
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_excludes_static_data_before_ordinary_execution() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_data(Value::from(
        (0..100_000).map(Value::from).collect::<Vec<_>>(),
    ))
    .expect("set static data");
    vm.set_memory_budget_config(Some(memory_budget(16 * 1024)));

    assert_eq!(
        vm.execute()
            .expect("static data is outside ordinary budget"),
        Value::Undefined
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_does_not_receive_credit_from_previous_results() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    let large_data = large_json_data(50_000);
    engine.add_data(large_data).expect("add large JSON data");

    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");

    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));
    assert!(matches!(
        vm.execute().expect("first execution"),
        Value::Array(_)
    ));

    vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));

    assert!(matches!(
        vm.execute(),
        Err(VmError::MemoryBudgetExceeded { .. })
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_accepts_compiled_suspendable_host_await() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(regorus::rvm::vm::ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(1024 * 1024)));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("budgeted suspendable execute"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));
    assert_eq!(
        vm.resume(Some(Value::from("response")))
            .expect("budgeted suspendable resume"),
        Value::from("response")
    );
}

#[cfg(feature = "rvm")]
#[test]
fn suspendable_native_resumes_accumulate_freed_requested_bytes() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_CHAINED_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(512 * 1024)));

    assert_eq!(
        vm.execute().expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    let resume_with_churn = || {
        let churn = vec![0_u8; 256 * 1024];
        core::hint::black_box(&churn);
        drop(churn);
        Ok(Some(String::from("\"response\"")))
    };
    vm.resume_to_c_string_for_ffi(resume_with_churn)
        .expect("first native resume remains within budget");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    assert!(matches!(
        vm.resume_to_c_string_for_ffi(resume_with_churn),
        Err(VmError::MemoryBudgetExceeded { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryBudgetExceeded { .. }
        }
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn correction_unbudgeted_vm_entries_do_not_inherit_parent_account() {
    let _guard = LimitGuard::lock();
    let program = compile_memory_budget_module(SPRINTF_QUOTE_MODULE, "data.limit.quoted");

    for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
        for entry_point in ["default", "name", "index"] {
            let mut outer = Some(mimalloc::limits::MemoryBudgetUsage::default());
            let mut vm = RegoVM::new();
            vm.set_execution_mode(mode);
            vm.load_program(program.clone());
            vm.set_input(Value::from("x".repeat(512)));

            let result =
                mimalloc::limits::with_memory_budget_usage_scope(outer, &mut outer, || {
                    let result = match entry_point {
                        "default" => vm.execute(),
                        "name" => vm.execute_entry_point_by_name("data.limit.quoted"),
                        _ => vm.execute_entry_point_by_index(0),
                    }
                    .expect("unbudgeted child execution succeeds");
                    assert!(matches!(
                        &result,
                        Value::String(value) if value.len() > 512
                    ));
                    assert_eq!(
                        mimalloc::limits::current_memory_budget_usage()
                            .expect("parent usage selected")
                            .requested_bytes(),
                        0,
                        "{mode:?} {entry_point} child allocations must remain unowned"
                    );

                    let parent_probe = vec![0_u8; 64];
                    core::hint::black_box(&parent_probe);
                    assert_eq!(
                        mimalloc::limits::current_memory_budget_usage()
                            .expect("parent usage restored")
                            .requested_bytes(),
                        64
                    );
                    drop(parent_probe);
                    assert_eq!(
                        mimalloc::limits::current_memory_budget_usage()
                            .expect("parent usage remains selected")
                            .requested_bytes(),
                        64
                    );
                    result
                });
            assert_eq!(outer.expect("parent usage captured").requested_bytes(), 64);

            assert!(matches!(&result, Value::String(value) if value.len() > 512));
        }
    }
}

#[cfg(feature = "rvm")]
#[test]
fn correction_unbudgeted_native_host_await_conversion_restores_parent_account() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    let mut outer = Some(mimalloc::limits::MemoryBudgetUsage::default());

    let (initial, resumed) =
        mimalloc::limits::with_memory_budget_usage_scope(outer, &mut outer, || {
            let initial = vm
                .execute_to_c_string_for_ffi()
                .expect("native execution suspends");
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Suspended { .. }
            ));
            assert_eq!(
                mimalloc::limits::current_memory_budget_usage()
                    .expect("parent usage selected")
                    .requested_bytes(),
                0
            );

            let resumed = vm
                .resume_to_c_string_for_ffi(|| Ok(Some("\"response\"".into())))
                .expect("native resume and conversion succeed");
            assert_eq!(resumed.as_bytes(), b"\"response\"");
            assert_eq!(
                mimalloc::limits::current_memory_budget_usage()
                    .expect("parent usage restored")
                    .requested_bytes(),
                0
            );

            let parent_probe = vec![0_u8; 64];
            core::hint::black_box(&parent_probe);
            assert_eq!(
                mimalloc::limits::current_memory_budget_usage()
                    .expect("parent usage remains selected")
                    .requested_bytes(),
                64
            );
            drop(parent_probe);
            assert_eq!(
                mimalloc::limits::current_memory_budget_usage()
                    .expect("parent usage remains selected")
                    .requested_bytes(),
                64
            );
            (initial, resumed)
        });
    assert_eq!(outer.expect("parent usage captured").requested_bytes(), 64);

    assert!(!initial.as_bytes().is_empty());
    assert_eq!(resumed.as_bytes(), b"\"response\"");
}

#[cfg(feature = "rvm")]
#[test]
fn correction_malformed_native_resume_preserves_over_budget_continuation() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(1024 * 1024)));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    let mut retained_probe = Vec::new();
    let malformed = vm.resume_to_c_string_for_ffi(|| {
        retained_probe.resize(1024 * 1024 + 1, 0);
        Ok(Some("{".into()))
    });
    assert!(
        matches!(malformed, Err(VmError::ArithmeticError { .. })),
        "unexpected malformed input error: {malformed:?}"
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    drop(retained_probe);
    assert!(matches!(
        vm.resume_to_c_string_for_ffi(|| Ok(Some("\"response\"".into()))),
        Err(VmError::MemoryBudgetExceeded { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryBudgetExceeded { .. }
        }
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_limit_during_valid_native_resume_conversion_preserves_typed_error() {
    let mut guard = LimitGuard::lock();
    let program = compile_memory_budget_module(SUSPENDABLE_HOST_AWAIT_MODULE, "data.limit.result");
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(program.clone());
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    let mut json = String::with_capacity(2 + 2 * 4096);
    json.push('[');
    for index in 0..4096 {
        if index > 0 {
            json.push(',');
        }
        json.push('0');
    }
    json.push(']');
    let retained_json = json.clone();

    regorus::utils::limits::check_memory_limit_if_needed()
        .expect("disabled global limit resets this thread's check state");
    let baseline_usage = global_allocation_stats_snapshot().allocated as u64;
    let global_limit = baseline_usage.saturating_add(32 * 1024);
    guard.set_absolute_limit(global_limit);

    let result = vm.resume_to_c_string_for_ffi(move || Ok(Some(json)));
    let post_parse_usage = global_allocation_stats_snapshot().allocated as u64;
    println!(
        "resume conversion RED: baseline={baseline_usage}, limit={global_limit}, post_parse={post_parse_usage}, error={result:?}, state={:?}",
        vm.execution_state()
    );
    core::hint::black_box(retained_json.as_str());
    assert!(
        post_parse_usage < global_limit,
        "partial Value allocations should be gone while the retained JSON remains"
    );

    let error = result.expect_err("valid array parsing should hit the global limit");
    assert!(
        matches!(
            error,
            VmError::MemoryLimitExceeded {
                usage,
                limit: observed_limit,
                ..
            } if observed_limit == global_limit && usage > global_limit
        ),
        "expected the original over-limit error, got {error:?}"
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryLimitExceeded { .. }
        }
    ));
    assert!(vm.get_registers().is_empty());
    assert!(vm.get_host_await_argument().is_none());
    assert!(vm.get_host_await_identifier().is_none());
    assert!(matches!(
        vm.resume(Some(Value::from("rejected"))),
        Err(VmError::InvalidResumeState { .. })
    ));

    regorus::set_global_memory_limit(None);
    regorus::utils::limits::check_memory_limit_if_needed()
        .expect("clearing the global limit resets this thread's check state");
    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("same VM can start a fresh execution"),
        Value::Undefined
    );
    assert_eq!(
        vm.resume_to_c_string_for_ffi(|| Ok(Some(String::from("\"independent\""))))
            .expect("fresh execution can resume")
            .as_bytes(),
        b"\"independent\""
    );
}

#[cfg(feature = "rvm")]
#[test]
fn correction_unbudgeted_initial_entry_limit_publishes_error() {
    let mut guard = LimitGuard::lock();
    let mut program = Program::new();
    for _ in 0..31 {
        program.add_instruction(Instruction::LoadTrue { dest: 0 }, None);
    }
    program.add_instruction(Instruction::Return { value: 0 }, None);

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(Arc::new(program));
    regorus::utils::limits::check_memory_limit_if_needed()
        .expect("reset disabled global check state");
    guard.set_below_current_usage();

    assert!(matches!(
        vm.execute(),
        Err(VmError::MemoryLimitExceeded { limit: 1, .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryLimitExceeded { limit: 1, .. }
        }
    ));
    assert_eq!(vm.get_pc(), 0);
    assert!(vm.get_registers().is_empty());
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_is_enforced_during_compiled_host_await_resume() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SUSPENDABLE_RESUME_BUDGET_MODULE);
    engine
        .add_data(large_json_data(20_000))
        .expect("add bounded resume data");

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_RESUME_BUDGET_MODULE,
        "data.limit.result",
    ));
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));
    #[cfg(feature = "explanations")]
    let trace = Arc::new(Mutex::new(InvocationTrace::default()));
    #[cfg(feature = "explanations")]
    vm.set_explanation_recorder(Box::new(InvocationRecorder(trace.clone())));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    assert!(matches!(
        vm.resume(Some(Value::from("response"))),
        Err(VmError::MemoryBudgetExceeded { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryBudgetExceeded { .. }
        }
    ));
    #[cfg(feature = "explanations")]
    trace.lock().expect("trace lock").assert_aborted();
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_configuration_is_latched_until_suspendable_execution_finishes() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(SUSPENDABLE_RESUME_BUDGET_MODULE);
    engine
        .add_data(large_json_data(20_000))
        .expect("add bounded resume data");

    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_RESUME_BUDGET_MODULE,
        "data.limit.result",
    ));
    vm.set_data(engine.get_data()).expect("set data");
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    vm.set_memory_budget_config(None);
    assert!(matches!(
        vm.resume(Some(Value::from("response"))),
        Err(VmError::MemoryBudgetExceeded { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Error {
            error: VmError::MemoryBudgetExceeded { .. }
        }
    ));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("next execution uses the cleared budget"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budget_load_program_abandons_suspended_continuation() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));
    #[cfg(feature = "explanations")]
    let trace = Arc::new(Mutex::new(InvocationTrace::default()));
    #[cfg(feature = "explanations")]
    vm.set_explanation_recorder(Box::new(InvocationRecorder(trace.clone())));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    vm.load_program(compile_memory_budget_module(
        SIMPLE_MODULE,
        "data.limit.allow",
    ));
    #[cfg(feature = "explanations")]
    trace.lock().expect("trace lock").assert_aborted();
    assert!(matches!(
        vm.resume(Some(Value::from("stale continuation"))),
        Err(VmError::InvalidResumeState { .. })
    ));
    #[cfg(feature = "explanations")]
    assert!(vm.take_explanation_recorder().is_some());
    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.allow")
            .expect("new program can execute after abandonment"),
        Value::Bool(true)
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_suspendable_missing_resume_value_preserves_host_await_continuation() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.load_program(compile_memory_budget_module(
        SUSPENDABLE_HOST_AWAIT_MODULE,
        "data.limit.result",
    ));
    vm.set_input(Value::from_json_str(r#"{"value":"request"}"#).expect("valid input JSON"));
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));

    assert_eq!(
        vm.execute_entry_point_by_name("data.limit.result")
            .expect("initial execution suspends"),
        Value::Undefined
    );
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    assert!(matches!(
        vm.resume(None),
        Err(VmError::MissingResumeValue { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));
    assert_eq!(
        vm.resume(Some(Value::from("response")))
            .expect("continuation remains resumable"),
        Value::from("response")
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_suspendable_unexpected_resume_value_preserves_step_continuation() {
    let _guard = LimitGuard::lock();
    let mut vm = RegoVM::new();
    vm.set_execution_mode(ExecutionMode::Suspendable);
    vm.set_step_mode(true);
    vm.load_program(compile_memory_budget_module(
        SIMPLE_MODULE,
        "data.limit.allow",
    ));
    vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));

    vm.execute_entry_point_by_name("data.limit.allow")
        .expect("first step");
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    assert!(matches!(
        vm.resume(Some(Value::from("unexpected"))),
        Err(VmError::UnexpectedResumeValue { .. })
    ));
    assert!(matches!(
        vm.execution_state(),
        ExecutionState::Suspended { .. }
    ));

    for _ in 0..32 {
        if !matches!(vm.execution_state(), ExecutionState::Suspended { .. }) {
            break;
        }
        vm.resume(None).expect("resume after rejected input");
    }
    assert_eq!(
        vm.execution_state(),
        &ExecutionState::Completed {
            result: Value::Bool(true)
        }
    );
}

#[cfg(feature = "rvm")]
#[test]
fn vm_memory_budgets_are_independent_across_threads() {
    let _guard = LimitGuard::lock();
    let mut engine = new_engine_with_module(LARGE_PARSE_MODULE);
    let large_data = large_json_data(50_000);
    engine
        .add_data(large_data.clone())
        .expect("add large JSON data");

    let entrypoint = Rc::from("data.limit.large_array");
    let compiled = engine
        .compile_with_entrypoint(&entrypoint)
        .expect("compile policy for VM");
    let program = Compiler::compile_from_policy(&compiled, &[entrypoint.as_ref()])
        .expect("compile VM program");
    let barrier = Arc::new(Barrier::new(2));

    std::thread::scope(|scope| {
        let constrained_program = program.clone();
        let constrained_data = large_data.clone();
        let constrained_barrier = barrier.clone();
        let constrained = scope.spawn(move || {
            let mut vm = RegoVM::new();
            vm.load_program(constrained_program);
            vm.set_data(constrained_data).expect("set constrained data");
            vm.set_memory_budget_config(Some(memory_budget(TIGHT_MEMORY_BUDGET_BYTES)));
            constrained_barrier.wait();
            vm.execute()
        });

        let relaxed_program = program.clone();
        let relaxed_barrier = barrier.clone();
        let relaxed = scope.spawn(move || {
            let mut vm = RegoVM::new();
            vm.load_program(relaxed_program);
            vm.set_data(large_data).expect("set relaxed data");
            vm.set_memory_budget_config(Some(memory_budget(RELAXED_MEMORY_BUDGET_BYTES)));
            relaxed_barrier.wait();
            vm.execute()
        });

        assert!(matches!(
            constrained.join().expect("constrained thread"),
            Err(VmError::MemoryBudgetExceeded { .. })
        ));
        match relaxed
            .join()
            .expect("relaxed thread")
            .expect("relaxed execution")
        {
            Value::Array(values) => assert_eq!(values.len(), 50_000),
            value => panic!("expected relaxed array, got {value:?}"),
        }
    });
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_path_rendering_preserves_memory_errors() {
    use regorus::explain::{ExplainError, PartialEvalSettings, UnknownPath};

    let mut guard = LimitGuard::lock();
    let mut engine = Engine::new();
    engine
        .add_policy("p.rego".into(), "package test\nallow := true".into())
        .unwrap();
    let compiled = engine
        .compile_with_entrypoint(&"data.test.allow".into())
        .unwrap();
    let program = Compiler::compile_from_policy(&compiled, &["data.test.allow"]).unwrap();
    // A value supplied at an unknown path, and overlapping unknowns.
    for (input, unknowns) in [
        (r#"{"foo": 1}"#, vec![vec!["foo"]]),
        ("{}", vec![vec!["foo"], vec!["foo", "bar"]]),
    ] {
        let mut vm = RegoVM::new();
        vm.load_program(program.clone());
        vm.set_input(Value::from_json_str(input).unwrap());
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = unknowns.into_iter().map(UnknownPath::input_keys).collect();
        vm.set_partial_eval_settings(settings);
        guard.set_below_current_usage();
        let result = vm.partial_eval("data.test.allow");
        guard.disable_limit();
        assert!(
            matches!(
                result,
                Err(ExplainError::Vm(VmError::MemoryLimitExceeded { .. }))
            ),
            "{result:?}"
        );
    }
}

#[cfg(feature = "explanations")]
fn partial_eval_vm(source: &str, filename: String) -> RegoVM {
    let mut engine = Engine::new();
    engine.add_policy(filename, source.into()).unwrap();
    let compiled = engine
        .compile_with_entrypoint(&"data.test.allow".into())
        .unwrap();
    let mut vm = RegoVM::new();
    vm.load_program(Compiler::compile_from_policy(&compiled, &["data.test.allow"]).unwrap());
    vm
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_root_and_numeric_validation_preserves_memory_errors() {
    use regorus::explain::{
        ExplainError, PartialEvalSettings, PathSegment, UnknownPath, UnknownRoot,
    };

    let mut guard = LimitGuard::lock();
    for root in [UnknownRoot::Input, UnknownRoot::Context] {
        for (input, segments, duplicate) in [
            ("true", vec![], false),
            ("[1]", vec![PathSegment::Index(0)], false),
            ("null", vec![], true),
            ("[]", vec![PathSegment::Index(0)], true),
        ] {
            let mut vm = partial_eval_vm("package test\nallow := true", "p.rego".into());
            let input = Value::from_json_str(input).unwrap();
            vm.set_input(input.clone());
            vm.set_context(input);
            let path = UnknownPath::new(root, segments);
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = if duplicate {
                vec![path.clone(), path]
            } else {
                vec![path]
            };
            vm.set_partial_eval_settings(settings);
            guard.set_below_current_usage();
            let result = vm.partial_eval("data.test.allow");
            guard.disable_limit();
            assert!(
                matches!(
                    result,
                    Err(ExplainError::Vm(VmError::MemoryLimitExceeded { .. }))
                ),
                "{root:?}, duplicate={duplicate}: {result:?}"
            );
            let result = vm.partial_eval("data.test.allow");
            assert!(
                matches!(
                    result,
                    Err(ExplainError::UnknownValueSupplied { .. })
                        | Err(ExplainError::InvalidUnknownPath { .. })
                ),
                "{result:?}"
            );
            assert_eq!(
                vm.execute_entry_point_by_name("data.test.allow").unwrap(),
                Value::Bool(true)
            );
        }
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_entry_memory_failure_publishes_error_state() {
    use regorus::explain::ExplainError;

    let mut guard = LimitGuard::lock();
    let mut vm = partial_eval_temporary_vm(None);
    assert_eq!(vm.partial_eval("entry").unwrap().result, Value::Bool(true));
    guard.set_below_current_usage();
    let result = vm.partial_eval("entry");
    guard.disable_limit();
    let Err(ExplainError::Vm(error @ VmError::MemoryLimitExceeded { limit: 1, .. })) = result
    else {
        panic!("expected entry memory failure, got {result:?}");
    };
    assert_eq!(vm.execution_state(), &ExecutionState::Error { error });
    assert!(vm.get_registers().is_empty());
    assert_eq!(vm.partial_eval("entry").unwrap().result, Value::Bool(true));
    assert_eq!(
        vm.execute_entry_point_by_name("entry").unwrap(),
        Value::Bool(true)
    );
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_transient_validation_memory_failure_publishes_error_state() {
    use regorus::explain::{
        ExplainError, PartialEvalSettings, PathSegment, ResidualStatus, UnknownPath, UnknownRoot,
    };

    let mut guard = LimitGuard::lock();
    for root in [UnknownRoot::Input, UnknownRoot::Context] {
        for global in [false, true] {
            for key_len in [8, 256 * 1024] {
                let mut vm = partial_eval_temporary_vm(None);
                vm.set_input(Value::new_object());
                vm.set_context(Value::new_object());
                let mut settings = PartialEvalSettings::default();
                settings.unknowns = vec![UnknownPath::new(
                    root,
                    [PathSegment::Key("x".repeat(key_len))],
                )];
                vm.set_partial_eval_settings(settings);
                if global {
                    guard.set_with_additional_budget(64 * 1024);
                } else {
                    vm.set_memory_budget_config(Some(memory_budget(64 * 1024)));
                }
                let result = vm.partial_eval("entry");
                guard.disable_limit();
                if key_len == 8 {
                    let report = result.unwrap();
                    assert_eq!(report.status, ResidualStatus::Exact);
                    assert_eq!(report.result, Value::Bool(true));
                } else {
                    let Err(ExplainError::Vm(error)) = result else {
                        panic!("expected validation memory failure, got {result:?}");
                    };
                    assert!(
                        if global {
                            matches!(error, VmError::MemoryLimitExceeded { usage, limit, .. }
                                if usage > limit)
                        } else {
                            matches!(error, VmError::MemoryBudgetExceeded { usage, budget, .. }
                                if usage > budget && budget == 64 * 1024)
                        },
                        "{root:?}, global={global}: {error:?}"
                    );
                    assert_eq!(vm.execution_state(), &ExecutionState::Error { error });
                    assert!(vm.get_registers().is_empty());
                }
                vm.set_memory_budget_config(None);
                let report = vm.partial_eval("entry").unwrap();
                assert_eq!(report.status, ResidualStatus::Exact);
                assert_eq!(report.result, Value::Bool(true));
                let mut settings = PartialEvalSettings::default();
                settings.unknowns = vec![UnknownPath::new(root, [])];
                vm.set_partial_eval_settings(settings);
                assert!(matches!(
                    vm.partial_eval("entry"),
                    Err(ExplainError::UnknownValueSupplied { .. })
                ));
                assert_eq!(vm.execution_state(), &ExecutionState::Ready);
                vm.set_partial_eval_settings(PartialEvalSettings::default());
                assert_eq!(vm.partial_eval("entry").unwrap().result, Value::Bool(true));
                assert_eq!(
                    vm.execute_entry_point_by_name("entry").unwrap(),
                    Value::Bool(true)
                );
            }
        }
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_serialization_preflight_memory_failure_publishes_error_state() {
    use regorus::explain::{ExplainError, PartialEvalSettings, UnknownPath};

    for key_len in [8, 8 * 1024] {
        std::thread::spawn(move || {
            let mut guard = LimitGuard::lock();
            let mut vm = partial_eval_temporary_vm(None);
            let key = "\0".repeat(key_len);
            vm.set_input(
                regorus::value::Object::from_iter([(Value::from(key.as_str()), Value::Bool(true))])
                    .into(),
            );
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = vec![UnknownPath::input_keys([key.as_str()])];
            vm.set_partial_eval_settings(settings);
            let before = mimalloc::current_thread_allocation_stats();
            guard.set_with_additional_budget(64 * 1024);
            let result = vm.partial_eval("entry");
            let after = mimalloc::current_thread_allocation_stats();
            let still_within_limit = regorus::check_global_memory_limit();
            guard.disable_limit();
            // The escaped JSON buffer's growth is denied before allocation, not by a checkpoint.
            assert!(
                after.peak - before.allocated < 64 * 1024,
                "{before:?}, {after:?}"
            );
            assert!(still_within_limit.is_ok(), "{still_within_limit:?}");
            if key_len == 8 {
                assert!(matches!(
                    result,
                    Err(ExplainError::UnknownValueSupplied { .. })
                ));
                assert_eq!(vm.execution_state(), &ExecutionState::Ready);
            } else {
                let Err(ExplainError::Vm(error @ VmError::MemoryLimitExceeded { .. })) = result
                else {
                    panic!("expected serialization preflight memory failure, got {result:?}");
                };
                assert!(
                    matches!(error, VmError::MemoryLimitExceeded { usage, limit, .. }
                    if usage > limit)
                );
                assert_eq!(vm.execution_state(), &ExecutionState::Error { error });
                assert!(vm.get_registers().is_empty());
            }
            let quoted = Value::from(key.as_str()).to_json_str_compact().unwrap();
            assert_eq!(
                vm.partial_eval("entry"),
                Err(ExplainError::UnknownValueSupplied {
                    path: format!("input[{quoted}]"),
                })
            );
            assert_eq!(vm.execution_state(), &ExecutionState::Ready);
            vm.set_partial_eval_settings(PartialEvalSettings::default());
            assert_eq!(vm.partial_eval("entry").unwrap().result, Value::Bool(true));
            assert_eq!(
                vm.execute_entry_point_by_name("entry").unwrap(),
                Value::Bool(true)
            );
        })
        .join()
        .expect("serialization preflight test thread");
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_transient_shadow_paths_are_budgeted() {
    use regorus::explain::{ExplainError, PartialEvalSettings, ResidualStatus, UnknownPath};
    use regorus::rvm::{Instruction, Program};

    let _guard = LimitGuard::lock();
    for move_prefix in [false, true] {
        for short_key in [false, true] {
            let key = "x".repeat(if short_key {
                8
            } else if move_prefix {
                32 * 1024
            } else {
                256 * 1024
            });
            let mut program = Program::new();
            program.literals.push(Value::from(key.as_str()));
            program.add_instruction(Instruction::LoadInput { dest: 0 }, None);
            program.add_instruction(
                Instruction::IndexLiteral {
                    dest: 0,
                    container: 0,
                    literal_idx: 0,
                },
                None,
            );
            if move_prefix {
                program.add_instruction(Instruction::Move { dest: 0, src: 0 }, None);
                program.add_instruction(Instruction::LoadTrue { dest: 0 }, None);
            }
            program.add_instruction(Instruction::Return { value: 0 }, None);
            program.add_entry_point("entry".into(), 0);
            let mut vm = RegoVM::new();
            vm.load_program(Arc::new(program));
            vm.set_input(Value::new_object());
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = vec![if move_prefix {
                UnknownPath::input_keys([key.as_str(), "u"])
            } else {
                UnknownPath::input_keys(["u"])
            }];
            vm.set_partial_eval_settings(settings);
            vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                limit: NonZeroU64::new(if move_prefix { 80 * 1024 } else { 64 * 1024 }).unwrap(),
            }));
            let result = vm.partial_eval("entry");
            if short_key {
                assert_eq!(result.unwrap().status, ResidualStatus::Exact);
            } else {
                assert!(
                    matches!(
                        result,
                        Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
                    ),
                    "move_prefix={move_prefix}: {result:?}"
                );
            }
            vm.set_memory_budget_config(None);
            let result = vm.partial_eval("entry").unwrap();
            assert_eq!(result.status, ResidualStatus::Exact);
            assert_eq!(
                result.result,
                if move_prefix {
                    Value::Bool(true)
                } else {
                    Value::Undefined
                }
            );
        }
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_validation_is_in_the_memory_budget() {
    use regorus::explain::{ExplainError, PartialEvalSettings, UnknownPath};

    let _guard = LimitGuard::lock();
    let mut vm = partial_eval_vm("package test\nallow := true", "p.rego".into());
    vm.set_input(Value::new_object());
    let key = "x".repeat(256 * 1024);
    let path = UnknownPath::input_keys([key.as_str()]);
    let mut settings = PartialEvalSettings::default();
    settings.unknowns = vec![path.clone(), path];
    vm.set_partial_eval_settings(settings);
    vm.set_memory_budget_config(Some(MemoryBudgetConfig {
        limit: NonZeroU64::new(64 * 1024).unwrap(),
    }));
    assert!(matches!(
        vm.partial_eval("data.test.allow"),
        Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
    ));
    vm.set_memory_budget_config(None);
    assert!(matches!(
        vm.partial_eval("data.test.allow"),
        Err(ExplainError::InvalidUnknownPath { .. })
    ));
    vm.set_partial_eval_settings(PartialEvalSettings::default());
    assert_eq!(
        vm.partial_eval("data.test.allow").unwrap().result,
        Value::Bool(true)
    );
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_warning_is_in_the_memory_budget() {
    use regorus::explain::{ExplainError, PartialEvalSettings, ResidualStatus, UnknownPath};

    let _guard = LimitGuard::lock();
    for filename_len in [8, 256 * 1024] {
        let source = "package test\nallow if { input.foo }";
        let mut vm = partial_eval_vm(source, "p".repeat(filename_len));
        vm.set_input(Value::new_object());
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![UnknownPath::input_keys(["foo"])];
        vm.set_partial_eval_settings(settings);
        vm.set_memory_budget_config(Some(MemoryBudgetConfig {
            limit: NonZeroU64::new(64 * 1024).unwrap(),
        }));
        let result = vm.partial_eval("data.test.allow");
        if filename_len > 64 * 1024 {
            assert!(matches!(
                result,
                Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
            ));
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::MemoryBudgetExceeded { .. }
                }
            ));
            assert!(vm.get_registers().is_empty());
        } else {
            assert_eq!(result.unwrap().status, ResidualStatus::Unsupported);
        }
        vm.set_memory_budget_config(None);
        let report = vm.partial_eval("data.test.allow").unwrap();
        assert_eq!(report.status, ResidualStatus::Unsupported);
        assert_eq!(report.warnings.len(), 1);
        assert!(report.warnings[0].len() >= filename_len);
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_warning_after_vm_error_is_budgeted() {
    use regorus::explain::{ExplainError, PartialEvalSettings, ResidualStatus, UnknownPath};
    use regorus::rvm::program::SpanInfo;

    let _guard = LimitGuard::lock();
    for filename_len in [8, 256 * 1024] {
        let mut program = Program::new();
        let source = program.add_source("p".repeat(filename_len), "input == input".into());
        program.add_instruction(
            Instruction::LoadInput { dest: 0 },
            Some(SpanInfo::new(source, 1, 1, 5)),
        );
        program.add_instruction(
            Instruction::Eq {
                dest: 0,
                left: 0,
                right: 0,
            },
            Some(SpanInfo::new(source, 1, 1, 14)),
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
        let mut vm = RegoVM::new();
        vm.load_program(Arc::new(program));
        vm.set_input(Value::new_object());
        vm.set_strict_builtin_errors(true);
        let mut settings = PartialEvalSettings::default();
        settings.unknowns = vec![UnknownPath::input_keys(["foo"])];
        vm.set_partial_eval_settings(settings);
        vm.set_memory_budget_config(Some(MemoryBudgetConfig {
            limit: NonZeroU64::new(64 * 1024).unwrap(),
        }));
        let result = vm.partial_eval("entry");
        if filename_len > 64 * 1024 {
            assert!(matches!(
                result,
                Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
            ));
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::MemoryBudgetExceeded { .. }
                }
            ));
        } else {
            assert_eq!(result.unwrap().status, ResidualStatus::Unsupported);
            assert!(matches!(
                vm.execution_state(),
                ExecutionState::Error {
                    error: VmError::ArithmeticError { pc: 4, .. }
                }
            ));
        }
        assert!(vm.get_registers().is_empty());
        vm.set_memory_budget_config(None);
        assert_eq!(
            vm.partial_eval("entry").unwrap().status,
            ResidualStatus::Unsupported
        );
    }
}

#[cfg(feature = "explanations")]
fn partial_eval_temporary_vm(filename: Option<String>) -> RegoVM {
    use regorus::rvm::program::SpanInfo;

    let mut program = Program::new();
    let span = filename.map(|name| {
        let source = program.add_source(name, "input".into());
        SpanInfo::new(source, 1, 1, 5)
    });
    program.add_instruction(
        if span.is_some() {
            Instruction::LoadInput { dest: 0 }
        } else {
            Instruction::LoadTrue { dest: 0 }
        },
        span.clone(),
    );
    program.add_instruction(Instruction::Return { value: 0 }, span);
    program.add_entry_point("entry".into(), 0);
    let mut vm = RegoVM::new();
    vm.load_program(Arc::new(program));
    vm
}

#[cfg(feature = "explanations")]
fn partial_eval_temporary_check(
    vm: &mut RegoVM,
    budget: u64,
    guard: LimitGuard,
) -> Result<regorus::explain::PartialEvalResult, regorus::explain::ExplainError> {
    use regorus::explain::ExplainError;

    vm.set_memory_budget_config(Some(memory_budget(budget)));
    let before = mimalloc::current_thread_allocation_stats();
    let result = vm.partial_eval("entry");
    let after = mimalloc::current_thread_allocation_stats();
    drop(guard);
    assert!(
        before.peak - before.allocated < budget as i64,
        "setup must not hide the evaluation peak: {before:?}"
    );
    let memory_error = matches!(
        result,
        Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
    );
    let peak = after.peak - before.allocated;
    eprintln!("partial evaluation: budget={budget}, peak={peak}, memory_error={memory_error}");
    // Eliminating a temporary is as valid as checking it while it is live.
    assert!(
        memory_error || peak <= budget as i64,
        "transient allocation escaped the VM budget: budget={budget}, \
         before={before:?}, after={after:?}"
    );
    result
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_temporary_lookup_peak_is_accounted() {
    use regorus::explain::{PartialEvalSettings, ResidualStatus, UnknownPath, UnknownRoot};

    for root in [UnknownRoot::Input, UnknownRoot::Context] {
        for key_len in [8, 40 * 1024] {
            std::thread::spawn(move || {
                let guard = LimitGuard::lock();
                let mut vm = partial_eval_temporary_vm(None);
                vm.set_input(Value::new_object());
                vm.set_context(Value::new_object());
                let key = "x".repeat(key_len);
                let mut settings = PartialEvalSettings::default();
                settings.unknowns = vec![UnknownPath::new(
                    root,
                    vec![regorus::explain::PathSegment::Key(key)],
                )];
                vm.set_partial_eval_settings(settings);
                let result = partial_eval_temporary_check(&mut vm, 64 * 1024, guard);
                if key_len == 8 {
                    assert!(result.is_ok(), "small absent key must fit: {result:?}");
                }
                if let Ok(report) = result {
                    assert_eq!(report.status, ResidualStatus::Exact);
                    assert_eq!(report.result, Value::Bool(true));
                }
                let guard = LimitGuard::lock();
                vm.set_memory_budget_config(None);
                let report = vm.partial_eval("entry");
                vm.set_partial_eval_settings(PartialEvalSettings::default());
                let reused = vm.partial_eval("entry");
                drop(guard);
                let report = report.unwrap();
                assert_eq!(report.status, ResidualStatus::Exact);
                assert_eq!(report.result, Value::Bool(true));
                assert_eq!(reused.unwrap().result, Value::Bool(true));
            })
            .join()
            .expect("lookup peak test thread");
        }
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_temporary_path_rendering_peak_is_accounted() {
    use regorus::explain::{ExplainError, PartialEvalSettings, UnknownPath};

    for key in ["λ\"\\\n".into(), "x".repeat(20 * 1024)] {
        std::thread::spawn(move || {
            let guard = LimitGuard::lock();
            let mut vm = partial_eval_temporary_vm(None);
            let input =
                regorus::value::Object::from_iter([(Value::from(key.as_str()), Value::Bool(true))])
                    .into();
            vm.set_input(input);
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = vec![UnknownPath::input_keys([key.as_str()])];
            vm.set_partial_eval_settings(settings);
            let result = partial_eval_temporary_check(&mut vm, 96 * 1024, guard);
            if key.len() < 1024 {
                assert!(matches!(
                    result,
                    Err(ExplainError::UnknownValueSupplied { .. })
                ));
            }
            assert!(matches!(
                result,
                Err(ExplainError::UnknownValueSupplied { .. })
                    | Err(ExplainError::Vm(VmError::MemoryBudgetExceeded { .. }))
            ));
            let guard = LimitGuard::lock();
            vm.set_memory_budget_config(None);
            let expected = Value::from(key.as_str())
                .to_json_str_compact()
                .map(|quoted| format!("input[{quoted}]"));
            let diagnostic = vm.partial_eval("entry");
            vm.set_partial_eval_settings(PartialEvalSettings::default());
            let reused = vm.partial_eval("entry");
            drop(guard);
            match diagnostic {
                Err(ExplainError::UnknownValueSupplied { path }) => {
                    assert_eq!(path, expected.unwrap());
                }
                other => panic!("expected supplied-value diagnostic, got {other:?}"),
            }
            assert_eq!(reused.unwrap().result, Value::Bool(true));
        })
        .join()
        .expect("path rendering peak test thread");
    }
}

#[cfg(feature = "explanations")]
#[test]
fn partial_eval_temporary_warning_peak_is_accounted() {
    use regorus::explain::{PartialEvalSettings, ResidualStatus, UnknownPath};

    for filename_len in [8, 40 * 1024] {
        std::thread::spawn(move || {
            let guard = LimitGuard::lock();
            let mut vm = partial_eval_temporary_vm(Some("p".repeat(filename_len)));
            vm.set_input(Value::new_object());
            let mut settings = PartialEvalSettings::default();
            settings.unknowns = vec![UnknownPath::input_keys(["foo"])];
            vm.set_partial_eval_settings(settings);
            let result = partial_eval_temporary_check(&mut vm, 64 * 1024, guard);
            if filename_len == 8 {
                assert!(result.is_ok(), "small warning must fit: {result:?}");
            }
            if let Ok(report) = result {
                assert_eq!(report.status, ResidualStatus::Unsupported);
                assert_eq!(report.warnings.len(), 1);
            } else {
                assert!(matches!(
                    vm.execution_state(),
                    ExecutionState::Error {
                        error: VmError::MemoryBudgetExceeded { .. }
                    }
                ));
                assert!(vm.get_registers().is_empty());
            }
            let guard = LimitGuard::lock();
            vm.set_memory_budget_config(None);
            let report = vm.partial_eval("entry");
            vm.set_partial_eval_settings(PartialEvalSettings::default());
            let reused = vm.partial_eval("entry");
            drop(guard);
            let report = report.unwrap();
            assert_eq!(report.status, ResidualStatus::Unsupported);
            assert_eq!(
                report.warnings,
                vec![format!(
                    "partial evaluation unsupported: `Return` reads a value that depends on unknown input at {}:1:1",
                    "p".repeat(filename_len)
                )]
            );
            assert_eq!(reused.unwrap().status, ResidualStatus::Exact);
        })
        .join()
        .expect("warning peak test thread");
    }
}

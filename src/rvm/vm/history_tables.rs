// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Bounded typed history steps. A decision pins one revision/prefix and each active
//! rule pins its graph generation; no synchronization guard survives a dispatch.

use super::dispatch::InstructionOutcome;
use super::errors::{Result, VmError};
use super::execution_model::ExecutionState;
use super::machine::RegoVM;
use crate::languages::history_table::limits::RegorusLimits;
use crate::languages::history_table::store::{HistoryTableRuntime, RuleGeneration};
use crate::languages::history_table::{HistoryError, HistoryHandle, HistoryStore, Record};
use crate::rvm::program::Program;
use crate::utils::limits::LimitError;
use crate::value::Value;
use alloc::sync::Arc;
use alloc::vec::Vec;
use history_semantics::runtime::{BatchCursor, RuleRuntime};
use history_store::history::StoredHistory;
use history_store::store::Event as NumericEvent;
use history_syntax::RuleMode;
use junco_core::kernel::Bindings;
use junco_core::limits::Limits as _;
use junco_core::observation::ObservationWorld;

pub(super) struct HistoryAttachment {
    store: Arc<HistoryStore>,
    tables: Vec<Arc<HistoryTableRuntime>>,
}

impl core::fmt::Debug for HistoryAttachment {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("HistoryAttachment")
            .field("store", &self.store)
            .finish_non_exhaustive()
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(super) struct HistoryDecision {
    history: HistoryHandle,
    revision: u64,
    target_len: usize,
    request: NumericEvent,
}

#[derive(Debug)]
pub(super) struct ActiveHistoryRule {
    pc: usize,
    bindings: Bindings,
    instance: Arc<RuleGeneration>,
    cursor: BatchCursor,
    retried: bool,
}

impl HistoryAttachment {
    fn new(
        store: Arc<HistoryStore>,
        program: &Arc<Program>,
    ) -> core::result::Result<Self, HistoryError> {
        let mut tables = Vec::new();
        tables
            .try_reserve_exact(program.history_tables.len())
            .map_err(|_| HistoryError::AllocationFailed)?;
        for table in 0..program.history_tables.len() {
            tables.push(store.table_runtime(program, table)?);
        }
        Ok(Self { store, tables })
    }
}

impl HistoryDecision {
    fn check(
        &self,
        stored: &StoredHistory,
        limits: &mut RegorusLimits<'_>,
    ) -> core::result::Result<(), HistoryError> {
        limits.publication_checkpoint()?;
        if stored.revision() != self.revision || stored.len() < self.target_len {
            return Err(HistoryError::HistoryChanged {
                expected: self.revision,
                actual: stored.revision(),
            });
        }
        Ok(())
    }
}

impl VmError {
    pub(super) fn from_history(error: HistoryError, pc: usize) -> Self {
        match error {
            HistoryError::Limit(LimitError::TimeLimitExceeded { elapsed, limit }) => {
                VmError::TimeLimitExceeded { elapsed, limit, pc }
            }
            HistoryError::Limit(LimitError::MemoryLimitExceeded { usage, limit }) => {
                VmError::MemoryLimitExceeded { usage, limit, pc }
            }
            HistoryError::Limit(LimitError::ResourceLimitExceeded { used, limit }) => {
                VmError::ResourceLimitExceeded { used, limit, pc }
            }
            HistoryError::Limit(LimitError::RegexSizeLimitExceeded { limit }) => {
                VmError::RegexSizeLimitExceeded { limit, pc }
            }
            source => VmError::History { source, pc },
        }
    }
}
impl RegoVM {
    /// Attach the application-owned history service after loading the program.
    /// Numeric templates and initial graphs are prepared outside decision timing.
    pub fn attach_history(&mut self, store: Arc<HistoryStore>) -> Result<()> {
        self.ensure_history_idle()?;
        let attachment = HistoryAttachment::new(store, &self.program)
            .map_err(|error| VmError::from_history(error, self.pc))?;
        self.history_attachment = Some(attachment);
        self.history_input = None;
        self.clear_history_execution();
        Ok(())
    }

    /// Stage a request without appending it to the supplied history. Encoding registers
    /// the request's field names and first-use types with the attached store.
    pub fn set_history_input(&mut self, history: HistoryHandle, request: Record) -> Result<()> {
        self.ensure_history_idle()?;
        let attachment = self
            .history_attachment
            .as_ref()
            .ok_or(VmError::HistoryContextMissing { pc: self.pc })?;
        if !attachment.store.owns(&history.0.lock()) {
            return Err(VmError::from_history(
                HistoryError::WrongHistoryOwner,
                self.pc,
            ));
        }
        let request = attachment
            .store
            .encode(&request, &mut self.execution_timer)
            .map_err(|error| VmError::from_history(error, self.pc))?;
        self.history_input = Some((history, request));
        self.clear_history_execution();
        Ok(())
    }

    const fn ensure_history_idle(&self) -> Result<()> {
        // A failed suspendable run may leave a stale `Running` state; only suspension or an
        // unpublished decision means a history execution is still live.
        if matches!(self.execution_state, ExecutionState::Suspended { .. })
            || self.history_decision.is_some()
        {
            return Err(VmError::HistoryExecutionActive { pc: self.pc });
        }
        Ok(())
    }

    pub(super) fn clear_history_execution(&mut self) {
        self.history_decision = None;
        self.history_active_rule = None;
    }

    fn capture_history_decision(&mut self) -> Result<()> {
        if self.history_decision.is_some() {
            return Ok(());
        }
        let attachment = self
            .history_attachment
            .as_ref()
            .ok_or(VmError::HistoryContextMissing { pc: self.pc })?;
        let staged = self
            .history_input
            .as_ref()
            .ok_or(VmError::HistoryContextMissing { pc: self.pc })?;
        let history = staged.0.clone();
        let locked = history.0.lock();
        attachment
            .store
            .limits_for(&mut self.execution_timer)
            .publication_checkpoint()
            .map_err(|error| VmError::from_history(error.into(), self.pc))?;
        let revision = locked.numeric().revision();
        let target_len = locked.numeric().len();
        drop(locked);
        self.history_decision = Some(HistoryDecision {
            history,
            revision,
            target_len,
            request: staged.1,
        });
        Ok(())
    }

    pub(super) fn finish_history_execution(&mut self) -> Result<()> {
        let result = if let Some(decision) = self.history_decision.as_ref() {
            let locked = decision.history.0.lock();
            // Revalidate even terminal decisions: truncation may invalidate a pinned prefix.
            decision
                .check(
                    locked.numeric(),
                    &mut RegorusLimits {
                        timer: &mut self.execution_timer,
                        meter: None,
                    },
                )
                .map_err(|error| VmError::from_history(error, self.pc))
        } else {
            Ok(())
        };
        self.clear_history_execution();
        result
    }

    pub(super) fn execute_history_step(&mut self, params_index: u16) -> Result<InstructionOutcome> {
        let pc = self.pc;
        let params = self
            .program
            .instruction_data
            .history_step_params
            .get(usize::from(params_index))
            .ok_or(VmError::InvalidHistoryStepParams {
                index: params_index,
                pc,
            })?
            .clone();
        let table = self
            .program
            .history_tables
            .get(usize::from(params.table))
            .ok_or(VmError::InvalidHistoryTableIndex {
                index: params.table,
                pc,
            })?;
        table
            .rules
            .get(usize::from(params.rule))
            .ok_or(VmError::InvalidHistoryRuleIndex {
                table: params.table,
                rule: params.rule,
                pc,
            })?;
        if params.batch_size == 0 {
            return Err(VmError::InvalidHistoryBatchSize {
                batch_size: params.batch_size,
                pc,
            });
        }
        let batch_size = usize::try_from(params.batch_size).map_err(|_| {
            VmError::from_history(
                HistoryError::Invariant {
                    message: "history batch_size does not fit usize",
                },
                pc,
            )
        })?;
        self.capture_history_decision()?;
        let attachment = self
            .history_attachment
            .as_ref()
            .ok_or(VmError::HistoryContextMissing { pc })?;
        let runtime = attachment
            .tables
            .get(usize::from(params.table))
            .cloned()
            .ok_or(VmError::InvalidHistoryTableIndex {
                index: params.table,
                pc,
            })?;
        let slot = runtime.rules.get(usize::from(params.rule)).ok_or(
            VmError::InvalidHistoryRuleIndex {
                table: params.table,
                rule: params.rule,
                pc,
            },
        )?;
        let decision = self
            .history_decision
            .as_ref()
            .ok_or(VmError::HistoryContextMissing { pc })?;
        // A loaded program fixes parameters at each PC; loading another clears active execution.
        if self
            .history_active_rule
            .as_ref()
            .is_some_and(|active| active.pc != pc)
        {
            return Err(VmError::from_history(
                HistoryError::Invariant {
                    message: "history continuation belongs to another instruction",
                },
                pc,
            ));
        }
        let mut world = ObservationWorld;
        let mut limits = attachment.store.limits_for(&mut self.execution_timer);
        let mut unmatched = false;
        if self.history_active_rule.is_none() {
            let instance = Arc::clone(&slot.current.lock());
            // Lock graph before history consistently; retain both guards through validation.
            let mut graph = instance.lock();
            let locked = decision.history.0.lock();
            let stored = locked.numeric();
            decision
                .check(stored, &mut limits)
                .map_err(|error| VmError::from_history(error, pc))?;
            if let Some(bindings) = RuleRuntime::bindings(&slot.template, &decision.request) {
                // Native provenance: this locked record is the staged history, and
                // same-revision observations extend its previously recorded word.
                let cursor = graph.resume_cursor(&bindings, stored, decision.target_len);
                drop(locked);
                drop(graph);
                self.history_active_rule = Some(ActiveHistoryRule {
                    pc,
                    bindings,
                    instance,
                    cursor,
                    retried: false,
                });
            } else {
                unmatched = true;
            }
        }
        if unmatched {
            // A request outside the head leaves the rule vacuously honored.
            self.set_register(params.dest, Value::Bool(true))?;
            return Ok(InstructionOutcome::Continue);
        }
        let active = self
            .history_active_rule
            .as_mut()
            .ok_or(VmError::HistoryContextMissing { pc })?;
        // Keep graph-before-history order through the fold and successful publication.
        let mut graph = active.instance.lock();
        let locked = decision.history.0.lock();
        let stored = locked.numeric();
        decision
            .check(stored, &mut limits)
            .map_err(|error| VmError::from_history(error, pc))?;
        let outcome = graph.advance_cursor(
            &mut active.cursor,
            &active.bindings,
            stored,
            decision.target_len,
            batch_size,
            &mut limits,
            &mut world,
        );
        match outcome {
            Ok(answer) => {
                drop(locked);
                drop(graph);
                match answer {
                    None => Ok(InstructionOutcome::Repeat),
                    Some(answer) => {
                        self.history_active_rule = None;
                        let violated = match slot.mode {
                            RuleMode::Require => !answer,
                            RuleMode::Forbid => answer,
                        };
                        self.set_register(params.dest, Value::Bool(!violated))?;
                        Ok(InstructionOutcome::Continue)
                    }
                }
            }
            Err(HistoryError::GraphBudget { .. } | HistoryError::GraphIndex) if !active.retried => {
                let exhausted = Arc::clone(&active.instance);
                drop(locked);
                drop(graph);
                let replacement = attachment
                    .store
                    .generation(&slot.template, false, &mut limits, &mut world)
                    .map_err(|error| VmError::from_history(error, pc))?;
                let replacement = slot.replace(&exhausted, replacement);
                let cursor = replacement.lock().root_cursor();
                active.instance = replacement;
                active.cursor = cursor;
                active.retried = true;
                Ok(InstructionOutcome::Repeat)
            }
            Err(error) => Err(VmError::from_history(error, pc)),
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(
        clippy::unwrap_used,
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects
    )]

    use super::*;
    use crate::languages::history_table::Value as Field;
    use crate::languages::rego::compiler::Compiler;
    use crate::rvm::program::Program;
    use crate::rvm::vm::ExecutionMode;
    use crate::utils::limits::ExecutionTimer;
    use alloc::vec;
    use history_store::{graph::GRAPH_ARENA_BYTES, StoreLimits};
    use junco_core::limits::MAX_GRAPH_BYTES;

    const ANY: &str = "{}";
    const ACTOR: &str = r#"{"principal": actor}"#;
    const EQUALITY: &str = "{principal == actor}";
    const THREE_ACTIONS: &str = r#"[{action == "a"}, {action == "b"}, {action == "c"}]"#;

    /// One-rule `require` program `data.t.r0` with every step patched to `batch`.
    fn program(request: &str, language: &str, batch: u32) -> Arc<Program> {
        let mut engine = crate::Engine::new();
        engine
            .add_policy(
                "t.rego".into(),
                alloc::format!(
                    "package t\nimport rego.v1\nr0 := history.require({request}, {language})\n"
                ),
            )
            .unwrap();
        let policy = engine.compile_with_entrypoint(&"data.t.r0".into()).unwrap();
        let mut program =
            (*Compiler::compile_from_policy(&policy, &["data.t.r0"]).unwrap()).clone();
        for params in &mut program.instruction_data.history_step_params {
            params.batch_size = batch;
        }
        Arc::new(program)
    }

    fn event(_store: &HistoryStore, principal: &str, action: &str) -> Record {
        Record::new([
            ("principal", Field::str(principal)),
            ("action", Field::str(action)),
            ("resource", Field::str("doc")),
        ])
    }

    fn vm(store: &Arc<HistoryStore>, history: &HistoryHandle, program: &Arc<Program>) -> RegoVM {
        let mut vm = RegoVM::new();
        vm.load_program(Arc::clone(program));
        vm.attach_history(Arc::clone(store)).unwrap();
        vm.set_history_input(history.clone(), event(store, "alice", "release"))
            .unwrap();
        vm
    }

    fn lazy_instance(vm: &RegoVM) -> Arc<RuleGeneration> {
        let attachment = vm.history_attachment.as_ref().unwrap();
        let table = &attachment.tables[0];
        let slot = &table.rules[0];
        let instance = attachment
            .store
            .generation(
                &slot.template,
                false,
                &mut attachment.store.limits_for(&mut ExecutionTimer::new(None)),
                &mut ObservationWorld,
            )
            .unwrap();
        *slot.current.lock() = Arc::clone(&instance);
        instance
    }

    fn atoms_or(atoms: impl Iterator<Item = alloc::string::String>) -> alloc::string::String {
        // A balanced tree keeps expression nesting under the parser's limit of 32; one
        // alternative per line because the lexer caps lines at 1024 columns.
        let mut level: Vec<_> = atoms.collect();
        while level.len() > 1 {
            level = level
                .chunks(2)
                .map(|pair| match *pair {
                    [ref left, ref right] => alloc::format!("({left} |\n{right})"),
                    _ => pair[0].clone(),
                })
                .collect();
        }
        level.pop().unwrap_or_default()
    }

    fn decide(
        vm: &mut RegoVM,
        store: &HistoryStore,
        history: &HistoryHandle,
        events: &[Record],
        request: &Record,
    ) -> Value {
        store.truncate(history, 0).unwrap();
        store.append(history, events).unwrap();
        vm.set_history_input(history.clone(), request.clone())
            .unwrap();
        vm.execute_entry_point_by_name("data.t.r0").unwrap()
    }

    #[test]
    fn negative_tests_cache_one_positive_equality_without_presence_atoms() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let program = program(ACTOR, r#"{principal != "alice"}"#, 256);
        let mut vm = vm(&store, &history, &program);
        vm.set_execution_mode(ExecutionMode::RunToCompletion);
        let instance = lazy_instance(&vm);
        let alice = event(&store, "alice", "read");
        let bob = event(&store, "bob", "read");
        assert_eq!(
            decide(&mut vm, &store, &history, &[bob], &alice),
            Value::Bool(true)
        );
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                core::slice::from_ref(&alice),
                &alice
            ),
            Value::Bool(false)
        );
        assert_eq!(instance.lock().work_counters().successor_misses, 2);
    }

    #[test]
    fn absorbing_states_skip_event_caches() {
        for (regex, expected, visits, count) in [
            ("true", Value::Bool(true), 1, 1),
            ("any", Value::Bool(true), 0, 2),
            ("false", Value::Bool(false), 0, 2),
        ] {
            let store = Arc::new(HistoryStore::new());
            let history = store.new_history().unwrap();
            let program = program(ACTOR, regex, 256);
            let mut vm = vm(&store, &history, &program);
            vm.set_execution_mode(ExecutionMode::RunToCompletion);
            let instance = lazy_instance(&vm);
            let alice = event(&store, "alice", "read");
            assert_eq!(
                decide(
                    &mut vm,
                    &store,
                    &history,
                    &[alice.clone(), alice.clone()][..count],
                    &alice
                ),
                expected
            );
            let runtime = instance.lock();
            assert_eq!(runtime.work_counters().events, visits);
            assert_eq!(runtime.work_counters().successor_misses, 0);
            assert_eq!(runtime.work_counters().event_classes, 0);
        }
    }

    #[test]
    fn derivative_cycles_keep_distinct_residuals_and_stabilize() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let program = program(
            ACTOR,
            r#"star([{principal == "alice"}, {principal == "bob"}])"#,
            256,
        );
        let mut vm = vm(&store, &history, &program);
        vm.set_execution_mode(ExecutionMode::RunToCompletion);
        let instance = lazy_instance(&vm);
        let alice = event(&store, "alice", "read");
        let bob = event(&store, "bob", "read");
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                &[alice.clone(), bob.clone()],
                &alice
            ),
            Value::Bool(true)
        );
        let before = {
            let runtime = instance.lock();
            runtime.work_counters().derivative_misses
        };
        for _ in 0..64 {
            assert_eq!(
                decide(
                    &mut vm,
                    &store,
                    &history,
                    &[alice.clone(), bob.clone()],
                    &alice
                ),
                Value::Bool(true)
            );
        }
        {
            let runtime = instance.lock();
            assert_eq!(runtime.work_counters().derivative_misses, before);
        }
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                core::slice::from_ref(&alice),
                &alice
            ),
            Value::Bool(false)
        );
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                &[alice.clone(), alice.clone()],
                &alice
            ),
            Value::Bool(false)
        );
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                &[alice.clone(), bob.clone(), alice.clone(), bob],
                &alice
            ),
            Value::Bool(true)
        );
    }

    #[test]
    fn folding_batches_matches_whole_word_without_answering_prefixes() {
        for batch in [1, 2, 3] {
            let store = Arc::new(HistoryStore::new());
            let history = store.new_history().unwrap();
            let program = program(
                ACTOR,
                &alloc::format!("[{EQUALITY}, {EQUALITY}, {EQUALITY}]"),
                batch,
            );
            let mut vm = vm(&store, &history, &program);
            vm.set_execution_mode(ExecutionMode::RunToCompletion);
            let alice = event(&store, "alice", "read");
            let bob = event(&store, "bob", "read");
            for events in [
                [alice.clone(), alice.clone(), alice.clone()],
                [alice.clone(), bob.clone(), alice.clone()],
            ] {
                let whole = decide(&mut vm, &store, &history, &events, &alice);
                assert_eq!(
                    whole,
                    if events[1] == alice {
                        Value::Bool(true)
                    } else {
                        Value::Bool(false)
                    }
                );
                for split in 0..=events.len() {
                    let prefix = decide(&mut vm, &store, &history, &events[..split], &alice);
                    assert_eq!(
                        prefix,
                        if split == 3 {
                            whole.clone()
                        } else {
                            Value::Bool(false)
                        }
                    );
                    store.append(&history, &events[split..]).unwrap();
                    vm.set_history_input(history.clone(), alice.clone())
                        .unwrap();
                    assert_eq!(vm.execute_entry_point_by_name("data.t.r0").unwrap(), whole);
                }
            }
            let star_program =
                super::tests::program(ACTOR, &alloc::format!("star({EQUALITY})"), batch);
            let mut star_vm = super::tests::vm(&store, &history, &star_program);
            star_vm.set_execution_mode(ExecutionMode::RunToCompletion);
            assert_eq!(
                decide(
                    &mut star_vm,
                    &store,
                    &history,
                    core::slice::from_ref(&alice),
                    &alice
                ),
                Value::Bool(true)
            );
            assert_eq!(
                decide(
                    &mut star_vm,
                    &store,
                    &history,
                    &[alice.clone(), bob],
                    &alice
                ),
                Value::Bool(false)
            );
        }
    }

    #[test]
    fn cold_history_decisions_consume_the_newest_event_first() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let read = event(&store, "alice", "read");
        let edit = event(&store, "alice", "edit");
        let suffix = program(ANY, r#"[any, {action == "edit"}]"#, 1);
        let mut suffix_vm = vm(&store, &history, &suffix);
        for (events, expected) in [
            ([read.clone(), read.clone(), edit.clone()], true),
            ([edit.clone(), read.clone(), read.clone()], false),
        ] {
            let instance = lazy_instance(&suffix_vm);
            assert_eq!(
                decide(&mut suffix_vm, &store, &history, &events, &edit),
                Value::Bool(expected)
            );
            assert_eq!(instance.lock().work_counters().events, 1);
        }

        let ordered = program(ANY, r#"[{action == "read"}, {action == "edit"}]"#, 1);
        let mut ordered_vm = vm(&store, &history, &ordered);
        for (events, expected) in [
            ([read.clone(), edit.clone()], true),
            ([edit.clone(), read.clone()], false),
        ] {
            assert_eq!(
                decide(&mut ordered_vm, &store, &history, &events, &edit),
                Value::Bool(expected)
            );
        }
    }

    #[test]
    fn retained_residuals_avoid_replay_without_changing_answers() {
        for mode in [ExecutionMode::RunToCompletion, ExecutionMode::Suspendable] {
            let store = Arc::new(HistoryStore::new());
            let history = store.new_history().unwrap();
            let matching = event(&store, "alice", "edit");
            let rejecting = event(&store, "alice", "read");
            store
                .append(&history, &vec![matching.clone(); 256])
                .unwrap();
            let program = program(ANY, r#"star({action == "edit"})"#, 512);
            let mut vm = vm(&store, &history, &program);
            vm.set_execution_mode(mode);
            let mut instance = lazy_instance(&vm);
            assert_eq!(
                vm.execute_entry_point_by_name("data.t.r0").unwrap(),
                Value::Bool(true)
            );

            let mut compare = |cold_events, reused_events, expected: Value| {
                for retain in [true, false] {
                    if !retain {
                        // A fresh runtime cannot reuse a cursor, but may reach an absorbing state.
                        instance = lazy_instance(&vm);
                    }
                    instance.lock().reset_work_events();
                    assert_eq!(
                        vm.execute_entry_point_by_name("data.t.r0").unwrap(),
                        expected
                    );
                    assert_eq!(
                        instance.lock().work_counters().events,
                        if retain { reused_events } else { cold_events },
                    );
                }
            };
            compare(256, 0, Value::Bool(true));
            store.append(&history, &[matching]).unwrap();
            compare(257, 1, Value::Bool(true));
            store.append(&history, &[rejecting]).unwrap();
            compare(1, 1, Value::Bool(false));
        }
    }

    #[cfg(feature = "cache")]
    #[test]
    fn precompile_keeps_the_typed_lazy_language() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let regex = alloc::format!("[any, {EQUALITY}, star({EQUALITY})]");
        let eager_program = program(ACTOR, &regex, 256);
        let lazy_program = program(ACTOR, &regex, 256);
        let mut eager = vm(&store, &history, &eager_program);
        let mut lazy = vm(&store, &history, &lazy_program);
        eager.set_execution_mode(ExecutionMode::RunToCompletion);
        lazy.set_execution_mode(ExecutionMode::RunToCompletion);
        let eager_instance = Arc::clone(
            &eager.history_attachment.as_ref().unwrap().tables[0].rules[0]
                .current
                .lock(),
        );
        let _lazy_instance = lazy_instance(&lazy);
        // Precompilation may already count misses; decisions must add none.
        let (derivative_misses, successor_misses) = {
            let runtime = eager_instance.lock();
            let counters = runtime.work_counters();
            (counters.derivative_misses, counters.successor_misses)
        };
        let alice = event(&store, "alice", "read");
        let bob = event(&store, "bob", "read");
        for (events, expected) in [
            (&[][..], Value::Bool(false)),
            (&[alice.clone()][..], Value::Bool(true)),
            (
                &[bob.clone(), alice.clone(), alice.clone()][..],
                Value::Bool(true),
            ),
            (&[alice.clone(), bob.clone()][..], Value::Bool(false)),
        ] {
            assert_eq!(
                decide(&mut eager, &store, &history, events, &alice),
                expected
            );
            assert_eq!(
                decide(&mut lazy, &store, &history, events, &alice),
                expected
            );
        }
        let runtime = eager_instance.lock();
        assert_eq!(runtime.work_counters().derivative_misses, derivative_misses);
        assert_eq!(runtime.work_counters().successor_misses, successor_misses);
    }

    #[test]
    fn event_class_lru_keeps_its_256_entry_ceiling() {
        let tests = atoms_or((0..17).flat_map(|id| {
            [
                alloc::format!(r#"{{principal == "identity-{id}"}}"#),
                alloc::format!(r#"{{action == "identity-{id}"}}"#),
            ]
        }));
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let program = program(ACTOR, &tests, 256);
        let mut vm = vm(&store, &history, &program);
        vm.set_execution_mode(ExecutionMode::RunToCompletion);
        let instance = lazy_instance(&vm);
        let mut first = None;
        for principal in 0..17 {
            for action in 0..17 {
                let event = event(
                    &store,
                    &alloc::format!("identity-{principal}"),
                    &alloc::format!("identity-{action}"),
                );
                first.get_or_insert(event.clone());
                assert_eq!(
                    decide(
                        &mut vm,
                        &store,
                        &history,
                        core::slice::from_ref(&event),
                        &event
                    ),
                    Value::Bool(true)
                );
            }
        }
        {
            let runtime = instance.lock();
            assert_eq!(runtime.work_counters().successor_misses, 289);
        }
        let first = first.unwrap();
        assert_eq!(
            decide(
                &mut vm,
                &store,
                &history,
                core::slice::from_ref(&first),
                &first
            ),
            Value::Bool(true)
        );
        let runtime = instance.lock();
        assert_eq!(runtime.work_counters().successor_misses, 290);
    }

    #[cfg(feature = "cache")]
    #[test]
    fn precompile_leaves_wide_typed_transitions_lazy() {
        for count in [9, 8] {
            let tests = atoms_or(
                (0..count).map(|id| alloc::format!(r#"{{principal == "identity-{id}"}}"#)),
            );
            let store = Arc::new(HistoryStore::new());
            let history = store.new_history().unwrap();
            let program = program(ACTOR, &tests, 256);
            let mut vm = vm(&store, &history, &program);
            vm.set_execution_mode(ExecutionMode::RunToCompletion);
            let instance = Arc::clone(
                &vm.history_attachment.as_ref().unwrap().tables[0].rules[0]
                    .current
                    .lock(),
            );
            let before = instance.lock().work_counters().successor_misses;
            let matching = event(&store, "identity-0", "read");
            let nonmatching = event(&store, "outside", "read");
            assert_eq!(
                decide(
                    &mut vm,
                    &store,
                    &history,
                    core::slice::from_ref(&matching),
                    &matching
                ),
                Value::Bool(true)
            );
            assert_eq!(
                decide(
                    &mut vm,
                    &store,
                    &history,
                    core::slice::from_ref(&nonmatching),
                    &nonmatching
                ),
                Value::Bool(false)
            );
            assert_eq!(
                instance.lock().work_counters().successor_misses == before,
                count == 8
            );
        }
    }

    #[test]
    fn compiled_runtime_uses_send_dependencies() {
        fn assert_send<T: Send>() {}
        assert_send::<RuleRuntime>();
    }

    #[test]
    fn batch_cursor_ends_and_retained_prefix_are_exact() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let event = event(&store, "alice", "edit");
        store.append(&history, &vec![event; 7]).unwrap();
        let program = program(ANY, "any", 3);
        let mut first = vm(&store, &history, &program);
        let instance = lazy_instance(&first);
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert_eq!(
            first
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            3
        );
        assert_eq!(instance.lock().cursor_positions()[0].3, 3);
        let mut second = vm(&store, &history, &program);
        assert!(matches!(
            second.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert_eq!(
            second
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            6
        );
        assert!(matches!(
            second.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert_eq!(instance.lock().cursor_positions()[0].3, 7);
        // A slower decision cannot replace the shared longer committed prefix.
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert_eq!(
            first
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            6
        );
        assert_eq!(instance.lock().cursor_positions()[0].3, 7);
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert!(first.history_active_rule.is_none());
        assert_eq!(instance.lock().cursor_positions()[0].3, 7);
    }

    #[test]
    fn rlimit_exhaustion_does_not_publish_a_cursor_or_replace_the_graph() {
        let store = Arc::new(HistoryStore::with_limits(StoreLimits {
            mlimit: None,
            rlimit: Some(2),
        }));
        let history = store.new_history().unwrap();
        let row = event(&store, "node-test", "node-read");
        store.append(&history, core::slice::from_ref(&row)).unwrap();
        let program = program(
            ANY,
            r#"{principal == "node-test", action == "node-read", resource == "doc"}"#,
            1,
        );
        let mut vm = vm(&store, &history, &program);
        let instance = lazy_instance(&vm);
        let pc = vm.pc;
        assert_eq!(
            vm.execute_history_step(0).unwrap_err(),
            VmError::ResourceLimitExceeded {
                used: 2,
                limit: 2,
                pc
            }
        );
        let active = vm.history_active_rule.as_ref().unwrap();
        assert!(!active.retried);
        assert!(Arc::ptr_eq(&active.instance, &instance));
        assert_eq!(active.cursor.consumed(), 0);
        assert!(instance.lock().cursor_positions().is_empty());
        assert_eq!(store.records(&history).unwrap(), vec![row]);
    }

    #[test]
    fn rlimit_charges_only_the_key_on_cold_and_warm_successors() {
        let store = Arc::new(HistoryStore::with_limits(StoreLimits {
            mlimit: None,
            rlimit: Some(3),
        }));
        let history = store.new_history().unwrap();
        let program = program(
            ANY,
            r#"{principal == "alice", action == "read", resource == "doc"}"#,
            1,
        );
        let mut vm = vm(&store, &history, &program);
        let instance = lazy_instance(&vm);
        let read = event(&store, "alice", "read");
        for hits in [0, 1] {
            // Replacing the history invalidates its cursor but preserves the successor cache.
            assert_eq!(
                decide(
                    &mut vm,
                    &store,
                    &history,
                    core::slice::from_ref(&read),
                    &read
                ),
                Value::Bool(true)
            );
            let runtime = instance.lock();
            assert_eq!(runtime.work_counters().successor_misses, 1);
            assert_eq!(runtime.work_counters().successor_hits, hits);
        }
    }

    #[test]
    fn failed_batch_and_final_answer_never_publish() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let mut empty_vm = vm(&store, &history, &program(ANY, "[]", 3));
        let empty_instance = lazy_instance(&empty_vm);
        empty_instance.lock().set_answer_checkpoint_failure(true);
        let pc = empty_vm.pc;
        assert!(
            matches!(empty_vm.execute_history_step(0).unwrap_err(), VmError::TimeLimitExceeded { pc: actual, .. } if actual == pc)
        );
        assert_eq!(
            empty_vm
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            0
        );
        assert!(empty_instance.lock().cursor_positions().is_empty());
        empty_instance.lock().set_answer_checkpoint_failure(false);
        assert!(matches!(
            empty_vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert_eq!(empty_instance.lock().cursor_positions()[0].3, 0);

        let event = event(&store, "alice", "edit");
        store.append(&history, &vec![event; 2]).unwrap();
        let mut final_vm = vm(&store, &history, &program(ANY, "any", 1));
        let final_instance = lazy_instance(&final_vm);
        assert!(matches!(
            final_vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        let entry = final_vm.history_active_rule.as_ref().unwrap().cursor;
        let retained = final_instance.lock().cursor_positions();
        final_instance.lock().set_answer_checkpoint_failure(true);
        let final_pc = final_vm.pc;
        assert!(
            matches!(final_vm.execute_history_step(0).unwrap_err(), VmError::TimeLimitExceeded { pc: actual, .. } if actual == final_pc)
        );
        let final_cursor = final_vm.history_active_rule.as_ref().unwrap().cursor;
        assert_eq!(final_cursor.consumed(), entry.consumed());
        assert_eq!(final_instance.lock().cursor_positions(), retained);
        final_instance.lock().set_answer_checkpoint_failure(false);
        assert!(matches!(
            final_vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert_eq!(final_instance.lock().cursor_positions()[0].3, 2);
    }

    #[test]
    fn graph_replacement_keeps_two_old_continuations_valid() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        store
            .append(
                &history,
                &[
                    event(&store, "alice", "a"),
                    event(&store, "alice", "b"),
                    event(&store, "alice", "c"),
                ],
            )
            .unwrap();
        let program = program(ANY, THREE_ACTIONS, 1);
        let mut first = vm(&store, &history, &program);
        let old = lazy_instance(&first);
        let mut second = vm(&store, &history, &program);
        let old_weak = Arc::downgrade(&old);
        let one_generation = store.graph_bytes();
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert!(matches!(
            second.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert_eq!(
            first
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            1
        );
        assert_eq!(
            second
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            2
        );
        assert!(Arc::ptr_eq(
            &first.history_active_rule.as_ref().unwrap().instance,
            &old
        ));
        assert!(Arc::ptr_eq(
            &second.history_active_rule.as_ref().unwrap().instance,
            &old
        ));
        let previous_bytes = old.lock().replace_graph_byte_pressure(MAX_GRAPH_BYTES);
        assert!(matches!(
            second.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        let replacement = Arc::clone(&second.history_active_rule.as_ref().unwrap().instance);
        assert!(!Arc::ptr_eq(&replacement, &old));
        assert_eq!(store.graph_bytes(), one_generation + GRAPH_ARENA_BYTES);
        assert_eq!(
            second
                .history_active_rule
                .as_ref()
                .unwrap()
                .cursor
                .consumed(),
            0
        );
        assert!(second.history_active_rule.as_ref().unwrap().retried);
        assert!(old_weak.upgrade().is_some());

        old.lock().replace_graph_byte_pressure(previous_bytes);
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert!(matches!(
            first.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert!(old_weak.upgrade().is_some());
        drop(old);
        assert!(old_weak.upgrade().is_none());
        assert_eq!(store.graph_bytes(), one_generation);
        for expected in [1, 2] {
            assert!(matches!(
                second.execute_history_step(0).unwrap(),
                InstructionOutcome::Repeat
            ));
            assert_eq!(
                second
                    .history_active_rule
                    .as_ref()
                    .unwrap()
                    .cursor
                    .consumed(),
                expected
            );
        }
        assert!(matches!(
            second.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert_eq!(replacement.lock().cursor_positions()[0].3, 3);
    }

    #[test]
    fn graph_recovery_has_one_retry_and_losing_replacements_drop() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        store
            .append(
                &history,
                &[
                    event(&store, "alice", "a"),
                    event(&store, "alice", "b"),
                    event(&store, "alice", "c"),
                ],
            )
            .unwrap();
        let program = program(ANY, THREE_ACTIONS, 1);
        let mut vm = vm(&store, &history, &program);
        let old = lazy_instance(&vm);
        old.lock().replace_graph_byte_pressure(MAX_GRAPH_BYTES);
        assert!(matches!(
            vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        let winner = Arc::clone(&vm.history_active_rule.as_ref().unwrap().instance);
        let table = Arc::clone(&vm.history_attachment.as_ref().unwrap().tables[0]);
        let slot = &table.rules[0];
        let two_generations = store.graph_bytes();
        let losing = store
            .generation(
                &slot.template,
                false,
                &mut store.limits_for(&mut ExecutionTimer::new(None)),
                &mut ObservationWorld,
            )
            .unwrap();
        let losing_weak = Arc::downgrade(&losing);
        assert_eq!(store.graph_bytes(), two_generations + GRAPH_ARENA_BYTES);
        let selected = slot.replace(&old, losing);
        assert!(Arc::ptr_eq(&selected, &winner));
        assert!(losing_weak.upgrade().is_none());
        assert_eq!(store.graph_bytes(), two_generations);
        // Recovery rebinds the replacement to the exhausted runtime's numeric store.
        assert!(Arc::ptr_eq(winner.lock().store(), old.lock().store()));
        winner.lock().replace_graph_byte_pressure(MAX_GRAPH_BYTES);
        let error = vm.execute_history_step(0).unwrap_err();
        assert!(matches!(
            error,
            VmError::History {
                source: HistoryError::GraphBudget { .. },
                ..
            }
        ));
        assert_eq!(
            vm.history_active_rule.as_ref().unwrap().cursor.consumed(),
            0
        );
        assert!(winner.lock().cursor_positions().is_empty());
    }

    #[test]
    fn hard_graph_share_admits_one_generation_and_free_table_hits() {
        let store = HistoryStore::with_limits(StoreLimits {
            mlimit: Some(2 * GRAPH_ARENA_BYTES),
            rlimit: None,
        });
        let history = store.new_history().unwrap();
        let program_a = program(ANY, "any", 1);
        let first = store.table_runtime(&program_a, 0).unwrap();
        assert!(Arc::ptr_eq(
            &first,
            &store.table_runtime(&program_a, 0).unwrap()
        ));
        assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
        let other = program(ANY, "any", 1);
        let arena = u64::try_from(GRAPH_ARENA_BYTES).unwrap();
        assert!(matches!(
            store.table_runtime(&other, 0),
            Err(HistoryError::Limit(LimitError::MemoryLimitExceeded { usage, limit }))
                if usage == 2 * arena && limit == arena
        ));
        // The history keeps the numeric store, and its meter, alive past the wrapper.
        let meter = Arc::clone(history.0.lock().store());
        drop(store);
        assert_eq!(meter.graph_bytes(), GRAPH_ARENA_BYTES);
        drop(first);
        assert_eq!(meter.graph_bytes(), 0);
    }

    #[test]
    fn table_eviction_reclaims_only_unpinned_graphs() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let event = event(&store, "alice", "edit");
        let keys = store.graph_bytes();
        let first = store.table_runtime(&program(ANY, "any", 1), 0).unwrap();
        let weak = Arc::downgrade(&first);
        let pinned = Arc::clone(&first.rules[0].current.lock());
        let pinned_weak = Arc::downgrade(&pinned);
        drop(first);
        for _ in 0..17 {
            store.table_runtime(&program(ANY, "any", 1), 0).unwrap();
        }
        assert!(weak.upgrade().is_none());
        assert!(pinned_weak.upgrade().is_some());
        assert_eq!(store.graph_bytes(), keys + 17 * GRAPH_ARENA_BYTES);
        store
            .append(&history, core::slice::from_ref(&event))
            .unwrap();
        assert_eq!(store.records(&history).unwrap(), vec![event]);
        drop(pinned);
        assert!(pinned_weak.upgrade().is_none());
        assert_eq!(store.graph_bytes(), keys + 16 * GRAPH_ARENA_BYTES);
    }

    #[test]
    fn terminal_snapshot_failure_retains_only_successful_batches() {
        let store = Arc::new(HistoryStore::new());
        let history = store.new_history().unwrap();
        let event = event(&store, "alice", "edit");
        store.append(&history, &vec![event; 2]).unwrap();
        let mut vm = vm(&store, &history, &program(ANY, "any", 1));
        let instance = lazy_instance(&vm);
        assert!(matches!(
            vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Repeat
        ));
        assert!(matches!(
            vm.execute_history_step(0).unwrap(),
            InstructionOutcome::Continue
        ));
        assert_eq!(instance.lock().cursor_positions()[0].3, 2);
        store.truncate(&history, 0).unwrap();
        let error = vm.finish_history_execution().unwrap_err();
        assert!(matches!(
            error,
            VmError::History {
                source: HistoryError::HistoryChanged {
                    expected: 0,
                    actual: 1
                },
                ..
            }
        ));
        assert!(vm.history_decision.is_none());
        assert!(vm.history_active_rule.is_none());
        assert_eq!(instance.lock().cursor_positions()[0].3, 2);
        assert_eq!(instance.lock().cursor_positions()[0].2, 0);
    }

    #[test]
    fn retained_cursor_lru_is_bounded_and_keeps_recent_histories() {
        let store = Arc::new(HistoryStore::new());
        let program = program(ANY, "any", 3);
        let first = store.new_history().unwrap();
        let initial = vm(&store, &first, &program);
        let instance = lazy_instance(&initial);
        let mut keys = Vec::new();
        for _ in 0..17 {
            let history = store.new_history().unwrap();
            keys.push(history.0.lock().id());
            let mut vm = vm(&store, &history, &program);
            assert!(matches!(
                vm.execute_history_step(0).unwrap(),
                InstructionOutcome::Continue
            ));
        }
        let runtime = instance.lock();
        let positions = runtime.cursor_positions();
        assert_eq!(positions.len(), 16);
        assert_eq!(positions[0].0, keys[16]);
        assert_eq!(positions[15].0, keys[1]);
        assert!(positions.iter().all(|cursor| cursor.1 == positions[0].1));
    }

    #[cfg(feature = "std")]
    #[test]
    fn typed_history_runtime_is_thread_safe() {
        fn send<T: Send>() {}
        fn send_sync<T: Send + Sync>() {}
        send_sync::<HistoryStore>();
        send::<RuleRuntime>();
        send::<RegoVM>();
    }
}

// Copyright (c) Microsoft Corporation. All rights reserved.
// Licensed under the MIT License.

//! One Junco record store per wrapper: its field registry, budgets, shared histories, and the
//! Program-keyed graph cache.

#![allow(clippy::redundant_pub_crate)]

use super::limits::RegorusLimits;
use super::HistoryError;
use crate::rvm::program::{HistoryTableRule, Program};
use crate::utils::limits::ExecutionTimer;
use alloc::sync::Arc;
use alloc::vec::Vec;
use history_semantics::runtime::RuleRuntime;
use history_store::limits::GraphReservation;
use history_store::store::Event as NumericEvent;
use history_store::{History, Store, StoreLimits};
use history_syntax::{Record, RuleMode, MAX_ARITY};
use junco_core::flat::{FlatHead, FlatPair, FlatTerm, FlatTest};
use junco_core::limits::Limits as _;
use junco_core::observation::ObservationWorld;
#[cfg(feature = "std")]
use parking_lot::Mutex;
#[cfg(not(feature = "std"))]
use spin::Mutex;

const HISTORY_CACHE_CAPACITY: usize = 16;

/// A Junco record store with up to `MAX_ARITY` named fields and a Program-keyed table cache.
/// A field's first value or rule constant fixes its type for every history of this store.
pub struct HistoryStore {
    store: Arc<Store>,
    tables: Mutex<Vec<TableCacheEntry>>,
}

impl core::fmt::Debug for HistoryStore {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("HistoryStore").finish_non_exhaustive()
    }
}

/// A shared, appendable record history owned by one [`HistoryStore`].
#[derive(Clone)]
pub struct HistoryHandle(pub(crate) Arc<Mutex<History>>);

impl core::fmt::Debug for HistoryHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("HistoryHandle").finish_non_exhaustive()
    }
}

/// A retained program Arc prevents pointer identity from being reused while cached.
struct TableCacheEntry {
    program: Arc<Program>,
    table: usize,
    runtime: Arc<HistoryTableRuntime>,
}

pub(crate) struct HistoryTableRuntime {
    pub(crate) rules: Vec<HistoryRuleSlot>,
}

pub(crate) struct HistoryRuleSlot {
    pub(crate) mode: RuleMode,
    pub(crate) template: FlatPair<u64>,
    pub(crate) current: Mutex<Arc<RuleGeneration>>,
}

/// One graph generation. Its arena stays charged to the store while any cursor pins it,
/// including after replacement or table eviction.
pub(crate) struct RuleGeneration {
    runtime: Mutex<RuleRuntime>,
    _arena: GraphReservation,
}

impl core::ops::Deref for RuleGeneration {
    type Target = Mutex<RuleRuntime>;

    fn deref(&self) -> &Self::Target {
        &self.runtime
    }
}

impl core::fmt::Debug for RuleGeneration {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("RuleGeneration").finish_non_exhaustive()
    }
}

impl HistoryRuleSlot {
    /// Replace only the exhausted generation; other callers may already have won.
    pub(crate) fn replace(
        &self,
        exhausted: &Arc<RuleGeneration>,
        replacement: Arc<RuleGeneration>,
    ) -> Arc<RuleGeneration> {
        let mut current = self.current.lock();
        if Arc::ptr_eq(&current, exhausted) {
            // Residual IDs belong to one graph; a replacement replays from its new root.
            *current = replacement;
        }
        Arc::clone(&current)
    }
}

impl Default for HistoryStore {
    fn default() -> Self {
        Self::with_limits(StoreLimits::default())
    }
}

impl HistoryStore {
    /// Create an empty store with no memory or matcher limits.
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a store with immutable matcher and retained-memory limits.
    ///
    /// # Panics
    /// Panics if the process exhausts store identifiers.
    #[allow(clippy::expect_used)]
    pub fn with_limits(limits: StoreLimits) -> Self {
        Self {
            store: Arc::new(
                Store::with_limits(MAX_ARITY, limits).expect("history store identifiers"),
            ),
            tables: Mutex::new(Vec::new()),
        }
    }

    /// Return the immutable limits for this store.
    pub fn limits(&self) -> StoreLimits {
        self.store.limits()
    }

    /// Accounted graph reservations and interned bytes; not process memory usage.
    pub fn graph_bytes(&self) -> usize {
        self.store.graph_bytes()
    }

    /// Logical bytes retained by this store's histories.
    pub fn history_bytes(&self) -> usize {
        self.store.history_bytes()
    }

    pub(crate) fn limits_for<'a>(&self, timer: &'a mut ExecutionTimer) -> RegorusLimits<'a> {
        RegorusLimits {
            timer,
            meter: Some(self.store.limiter()),
        }
    }

    pub(crate) fn owns(&self, history: &History) -> bool {
        Arc::ptr_eq(&self.store, history.store())
    }

    /// Encode a request against this store's fields, registering new names and types.
    pub(crate) fn encode(
        &self,
        record: &Record,
        timer: &mut ExecutionTimer,
    ) -> Result<NumericEvent, HistoryError> {
        self.store
            .encode_record(record, &mut self.limits_for(timer), &mut ObservationWorld)
    }

    /// Create an empty history owned by this store.
    pub fn new_history(&self) -> Result<HistoryHandle, HistoryError> {
        Ok(HistoryHandle(Arc::new(Mutex::new(History::new(
            Arc::clone(&self.store),
        )?))))
    }

    fn owned<'a>(&self, history: &'a HistoryHandle) -> Result<&'a Mutex<History>, HistoryError> {
        if self.owns(&history.0.lock()) {
            Ok(&history.0)
        } else {
            Err(HistoryError::WrongHistoryOwner)
        }
    }

    /// Append records in order. Every record is encoded first, so a field-type conflict
    /// appends nothing; committing may evict the oldest records under `mlimit`.
    pub fn append(&self, history: &HistoryHandle, records: &[Record]) -> Result<(), HistoryError> {
        let history = self.owned(history)?;
        let mut timer = ExecutionTimer::new(None);
        for record in records {
            self.encode(record, &mut timer)?;
        }
        let mut history = history.lock();
        for record in records {
            history.push(record.clone())?;
        }
        Ok(())
    }

    /// Remove a suffix; equal or larger lengths are no-ops.
    pub fn truncate(&self, history: &HistoryHandle, len: usize) -> Result<(), HistoryError> {
        self.owned(history)?.lock().truncate(len)
    }

    /// Return the retained record count.
    pub fn len(&self, history: &HistoryHandle) -> Result<usize, HistoryError> {
        Ok(self.owned(history)?.lock().len())
    }

    /// Return a copy of the retained records, oldest first.
    pub fn records(&self, history: &HistoryHandle) -> Result<Vec<Record>, HistoryError> {
        Ok(self.owned(history)?.lock().as_slice().to_vec())
    }

    /// Map a portable rule's named coordinates and constants onto this store.
    fn lower(
        &self,
        rule: &HistoryTableRule,
        limits: &mut RegorusLimits<'_>,
    ) -> Result<FlatPair<u64>, HistoryError> {
        let world = &mut ObservationWorld;
        // Registering through an unconstrained rule leaves variable-only fields untyped.
        let probe = history_syntax::Rule::new(
            history_syntax::RuleMode::Require,
            history_syntax::Head::new(rule.fields.iter().enumerate().map(|(i, field)| {
                (
                    field.clone(),
                    history_syntax::Pattern::variable(alloc::format!("v{i}")),
                )
            })),
            history_syntax::RegexExpr::all(),
        );
        self.store
            .lower_rule(&probe, limits, world)
            .map_err(compile_to_history)?;
        let registered = self.store.fields();
        let mut coordinates = Vec::new();
        coordinates
            .try_reserve_exact(rule.fields.len())
            .map_err(|_| HistoryError::AllocationFailed)?;
        for field in &rule.fields {
            let index = registered
                .iter()
                .position(|entry| entry.0 == *field)
                .ok_or(HistoryError::Invariant {
                    message: "registered history field is missing",
                })?;
            coordinates.push(history_syntax::Component::new(index));
        }
        let at = |local: history_syntax::Component| {
            coordinates
                .get(local.index())
                .copied()
                .ok_or(HistoryError::Invariant {
                    message: "history rule field has no store coordinate",
                })
        };
        let constant = |local: history_syntax::Component,
                        value: &history_syntax::Value,
                        budget: &mut RegorusLimits<'_>|
         -> Result<u64, HistoryError> {
            let field = rule
                .fields
                .get(local.index())
                .ok_or(HistoryError::Invariant {
                    message: "history rule constant uses an unnamed field",
                })?
                .clone();
            let event = self.store.encode_record(
                &Record::new([(field, value.clone())]),
                budget,
                &mut ObservationWorld,
            )?;
            Ok(event.component(at(local)?.index()))
        };
        let mut head = Vec::new();
        head.try_reserve_exact(self.store.capacity())
            .map_err(|_| HistoryError::AllocationFailed)?;
        head.resize(self.store.capacity(), FlatHead::Any);
        for (local, slot) in rule.source.head.iter().enumerate().take(rule.fields.len()) {
            let local = history_syntax::Component::new(local);
            *head
                .get_mut(at(local)?.index())
                .ok_or(HistoryError::Invariant {
                    message: "history store coordinate is out of range",
                })? = match *slot {
                FlatHead::Any => FlatHead::Any,
                FlatHead::Bind => FlatHead::Bind,
                FlatHead::Constant(ref value) => {
                    FlatHead::Constant(constant(local, value, limits)?)
                }
            };
        }
        let mut tests = Vec::new();
        tests
            .try_reserve_exact(rule.source.tests.len())
            .map_err(|_| HistoryError::AllocationFailed)?;
        for test in &rule.source.tests {
            limits.checkpoint()?;
            tests.push(match *test {
                FlatTest::Bool(value) => FlatTest::Bool(value),
                FlatTest::Atom {
                    field,
                    ref term,
                    positive,
                } => FlatTest::Atom {
                    field: at(field)?,
                    term: match *term {
                        FlatTerm::Constant(ref value) => {
                            FlatTerm::Constant(constant(field, value, limits)?)
                        }
                        FlatTerm::Variable(bound) => FlatTerm::Variable(at(bound)?),
                        FlatTerm::Absent => FlatTerm::Absent,
                    },
                    positive,
                },
                FlatTest::And(ref children) => FlatTest::And(children.clone()),
                FlatTest::Or(ref children) => FlatTest::Or(children.clone()),
            });
        }
        let lowered = FlatPair {
            head,
            tests,
            regexes: rule.source.regexes.clone(),
            root: rule.source.root,
        };
        lowered
            .validate()
            .map_err(|_| HistoryError::invalid_policy("$", "invalid portable history source"))?;
        Ok(lowered)
    }

    /// Build one graph generation, charging its arena to this store until it is dropped.
    pub(crate) fn generation(
        &self,
        template: &FlatPair<u64>,
        precompile: bool,
        limits: &mut RegorusLimits<'_>,
        world: &mut ObservationWorld,
    ) -> Result<Arc<RuleGeneration>, HistoryError> {
        let arena = self.store.reserve_graph_arena()?;
        let runtime = RuleRuntime::new(
            self.store.numeric_store(),
            template,
            precompile,
            limits,
            world,
        )?;
        Ok(Arc::new(RuleGeneration {
            runtime: Mutex::new(runtime),
            _arena: arena,
        }))
    }

    pub(crate) fn table_runtime(
        &self,
        program: &Arc<Program>,
        table: usize,
    ) -> Result<Arc<HistoryTableRuntime>, HistoryError> {
        if let Some(cached) = self.cached(program, table) {
            return Ok(cached);
        }
        let source = program
            .history_tables
            .get(table)
            .ok_or(HistoryError::Invariant {
                message: "invalid history table index",
            })?;
        let mut rules = Vec::new();
        rules
            .try_reserve_exact(source.rules.len())
            .map_err(|_| HistoryError::AllocationFailed)?;
        let mut timer = ExecutionTimer::new(None);
        let mut limits = self.limits_for(&mut timer);
        let mut world = ObservationWorld;
        for rule in &source.rules {
            let template = self.lower(rule, &mut limits)?;
            let generation = self.generation(&template, true, &mut limits, &mut world)?;
            rules.push(HistoryRuleSlot {
                mode: rule.mode,
                template,
                current: Mutex::new(generation),
            });
        }
        let runtime = Arc::new(HistoryTableRuntime { rules });
        limits.enforce_memory()?;
        let mut tables = self.tables.lock();
        // Compilation ran unlocked; another caller may already have populated this entry.
        if let Some(position) = tables
            .iter()
            .position(|entry| Arc::ptr_eq(&entry.program, program) && entry.table == table)
        {
            let entry = tables.remove(position);
            let cached = Arc::clone(&entry.runtime);
            tables.insert(0, entry);
            return Ok(cached);
        }
        if tables.len() >= HISTORY_CACHE_CAPACITY {
            tables.pop();
        } else {
            tables
                .try_reserve(1)
                .map_err(|_| HistoryError::AllocationFailed)?;
        }
        tables.insert(
            0,
            TableCacheEntry {
                program: Arc::clone(program),
                table,
                runtime: Arc::clone(&runtime),
            },
        );
        Ok(runtime)
    }

    fn cached(&self, program: &Arc<Program>, table: usize) -> Option<Arc<HistoryTableRuntime>> {
        let mut tables = self.tables.lock();
        let position = tables
            .iter()
            .position(|entry| Arc::ptr_eq(&entry.program, program) && entry.table == table)?;
        let entry = tables.remove(position);
        let runtime = Arc::clone(&entry.runtime);
        tables.insert(0, entry);
        Some(runtime)
    }
}

fn compile_to_history(error: junco_core::CompileError) -> HistoryError {
    match error {
        junco_core::CompileError::Runtime(error) => error,
        _ => HistoryError::invalid_policy("$", "invalid portable history source"),
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use history_syntax::Value;

    fn record(action: &str, amount: i64) -> Record {
        Record::new([
            ("action", Value::str(action)),
            ("amount", Value::int(amount)),
        ])
    }

    #[test]
    fn type_conflicts_append_nothing_and_truncation_is_suffix_only() {
        let store = HistoryStore::new();
        let history = store.new_history().unwrap();
        store
            .append(&history, &[record("a", 1), record("b", 2)])
            .unwrap();
        let conflict = Record::new([("amount", Value::str("ten"))]);
        assert!(matches!(
            store.append(&history, &[record("c", 3), conflict]),
            Err(HistoryError::FieldType { .. })
        ));
        assert_eq!(
            store.records(&history).unwrap(),
            [record("a", 1), record("b", 2)]
        );
        store.truncate(&history, 5).unwrap();
        store.truncate(&history, 1).unwrap();
        assert_eq!(store.records(&history).unwrap(), [record("a", 1)]);
    }

    #[test]
    fn histories_belong_to_their_store() {
        let store = HistoryStore::new();
        let other = HistoryStore::new();
        let history = store.new_history().unwrap();
        assert!(matches!(
            other.append(&history, &[record("a", 1)]),
            Err(HistoryError::WrongHistoryOwner)
        ));
        assert!(matches!(
            other.len(&history),
            Err(HistoryError::WrongHistoryOwner)
        ));
    }

    #[cfg(feature = "std")]
    #[test]
    fn stores_and_handles_are_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<HistoryStore>();
        assert_send_sync::<HistoryHandle>();
    }
}

#![cfg(feature = "runtime")]

use history_semantics::CompiledRule;
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr as R, Rule, RuleMode, TestExpr as T,
    Value,
};
use junco_core::HistoryError;
use std::sync::Arc;

fn record(actor: i64, action: &str, resource: i64, payload: i64) -> Record {
    Record::new([
        ("principal", Value::int(actor)),
        ("resource", Value::int(resource)),
        ("action", Value::str(action)),
        ("payload", Value::int(payload)),
    ])
}
fn test(f: &str, p: Pattern) -> T {
    T::atom(Comparison::Eq, AtomPattern::new(f, p))
}
fn require(tail: R) -> Rule {
    Rule::new(
        RuleMode::Require,
        Head::new([
            ("principal", Pattern::variable("p")),
            ("action", Pattern::constant("release")),
            ("resource", Pattern::variable("r")),
        ]),
        tail,
    )
}
fn prior_edit() -> Rule {
    require(R::concat([
        R::all(),
        R::test(T::and([
            test("action", Pattern::constant("edit")),
            test("principal", Pattern::variable("p")),
            test("resource", Pattern::variable("r")),
        ])),
        R::all(),
    ]))
}
#[test]
fn unmentioned_payload_survives_without_affecting_bindings() {
    let store = Arc::new(Store::new(4).unwrap());
    let mut compiled = CompiledRule::new(store.clone(), prior_edit()).unwrap();
    let events = [record(7, "edit", 9, 11), record(7, "edit", 9, 22)];
    let history = History::from_events(store, events.iter().cloned()).unwrap();
    for (p, r, expected) in [(7, 9, true), (8, 9, false), (7, 10, false)] {
        assert_eq!(
            compiled
                .accepts_history(&history, &record(p, "release", r, 2000))
                .unwrap(),
            Some(expected)
        );
    }
    assert_eq!(history.as_slice(), events.as_slice());
    assert_ne!(history.as_slice()[0], history.as_slice()[1]);
}
#[test]
fn a_fork_cannot_inherit_another_owners_terminal_residual() {
    let store = Arc::new(Store::new(4).unwrap());
    let mut rule = CompiledRule::new(
        store.clone(),
        require(R::star(R::test(test("action", Pattern::constant("read"))))),
    )
    .unwrap();
    let mut original = History::from_events(
        store,
        std::iter::repeat_with(|| record(7, "read", 9, 1)).take(2),
    )
    .unwrap();
    let probe = record(7, "release", 9, 2000);
    assert_eq!(rule.accepts_history(&original, &probe).unwrap(), Some(true));
    let mut fork = original.try_clone().unwrap();
    original.push(record(7, "edit", 9, 2)).unwrap();
    fork.push(record(7, "read", 9, 3)).unwrap();
    assert_eq!(original.len(), fork.len());
    assert_eq!(
        rule.accepts_history(&original, &probe).unwrap(),
        Some(false)
    );
    assert_eq!(rule.accepts_history(&fork, &probe).unwrap(), Some(true));
    assert_eq!(
        rule.accepts_history(&original, &probe).unwrap(),
        Some(false)
    );
    fork.truncate(1).unwrap();
    assert_eq!(rule.accepts_history(&fork, &probe).unwrap(), Some(true));
}
#[test]
fn checkpoint_errors_are_owner_specific_and_fail_before_mutation() {
    let store = Arc::new(Store::new(4).unwrap());
    let events = [record(7, "read", 9, 1), record(7, "read", 9, 2)];
    let mut history = History::from_events(store.clone(), events.clone()).unwrap();
    let checkpoint = history.checkpoint();
    let mut sibling = History::from_events(store, events.clone()).unwrap();
    assert_eq!(
        sibling.rollback(checkpoint),
        Err(HistoryError::WrongCheckpointOwner)
    );
    assert_eq!(sibling.as_slice(), events.as_slice());
    history.truncate(1).unwrap();
    assert_eq!(
        history.rollback(checkpoint),
        Err(HistoryError::CheckpointBeyondHistory)
    );
    assert_eq!(history.as_slice(), &events[..1]);
    history.push(events[1].clone()).unwrap();
    history.rollback(checkpoint).unwrap();
    let same_raw = History::from_events(Arc::new(Store::new(4).unwrap()), events).unwrap();
    assert_eq!(history, same_raw);
    assert_eq!(format!("{history:?}"), format!("{same_raw:?}"));
    assert_eq!(
        sibling.rollback(same_raw.checkpoint()),
        Err(HistoryError::WrongCheckpointOwner)
    );
}
#[test]
fn foreign_store_fails_before_candidate_encoding() {
    let store = Arc::new(Store::new(4).unwrap());
    let mut rule = CompiledRule::new(store.clone(), prior_edit()).unwrap();
    let foreign = History::new(Arc::new(Store::new(4).unwrap())).unwrap();
    let fields = store.fields();
    let bad = Record::new([("action", Value::int(1)), ("new", Value::int(2))]);
    assert_eq!(
        rule.accepts_history(&foreign, &bad),
        Err(HistoryError::WrongHistoryOwner)
    );
    assert_eq!(store.fields(), fields);
    assert!(foreign.is_empty());
}

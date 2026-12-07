#![cfg(feature = "runtime")]

use history_semantics::{Decision, Validator};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr as R, Rule, RuleMode, TestExpr as T,
    Ty, Value,
};
use junco_core::{CompileError, HistoryError, Request};
use std::sync::Arc;

fn text(fields: &[(&str, &str)]) -> Record {
    Record::new(fields.iter().map(|&(f, v)| (f, Value::str(v))))
}
fn atom(field: &str, cmp: Comparison, pattern: Pattern) -> T {
    T::atom(cmp, AtomPattern::new(field, pattern))
}
fn prior(test: T) -> R {
    R::concat([R::all(), R::test(test), R::all()])
}
fn check_rule(rule: Rule, history: &[Record], candidate: &Record) -> Decision<()> {
    let mut builder = Validator::builder(Arc::new(Store::new(4).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut v = builder.finish().unwrap();
    for r in history {
        assert!(v.check(Request::new(r.clone(), ())).unwrap().is_grant());
    }
    let decision = v.check(Request::new(candidate.clone(), ())).unwrap();
    assert_eq!(
        v.history().len(),
        history.len() + usize::from(decision.is_grant())
    );
    decision
}
fn forbid_send(test: T) -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([("action", Pattern::constant("send"))]),
        prior(test),
    )
}
#[test]
fn untrusted_read_blocks_send_but_an_unlabelled_read_does_not() {
    let rule = forbid_send(T::and([
        atom("action", Comparison::Eq, Pattern::constant("read")),
        atom("label", Comparison::Eq, Pattern::constant("untrusted")),
    ]));
    let send = text(&[("action", "send"), ("to", "bob")]);
    let labelled = text(&[("action", "read"), ("label", "untrusted"), ("path", "/x")]);
    assert!(
        matches!(check_rule(rule.clone(), &[labelled], &send), Decision::Denied(d) if d.index == 0)
    );
    assert!(check_rule(rule, &[text(&[("action", "read"), ("path", "/x")])], &send).is_grant());
}
#[test]
fn disequality_requires_a_present_label() {
    let rule = forbid_send(atom("label", Comparison::Neq, Pattern::constant("public")));
    let send = text(&[("action", "send")]);
    assert!(check_rule(rule.clone(), &[text(&[("action", "read")])], &send).is_grant());
    assert!(matches!(
        check_rule(
            rule,
            &[text(&[("action", "read"), ("label", "secret")])],
            &send
        ),
        Decision::Denied(_)
    ));
}
#[test]
fn absent_principal_does_not_bind_or_activate_a_requirement() {
    let rule = Rule::new(
        RuleMode::Require,
        Head::new([
            ("action", Pattern::constant("release")),
            ("principal", Pattern::variable("p")),
        ]),
        prior(T::and([
            atom("action", Comparison::Eq, Pattern::constant("edit")),
            atom("principal", Comparison::Eq, Pattern::variable("p")),
        ])),
    );
    assert!(check_rule(rule.clone(), &[], &text(&[("action", "release")])).is_grant());
    assert!(matches!(
        check_rule(
            rule,
            &[],
            &text(&[("action", "release"), ("principal", "alice")])
        ),
        Decision::Denied(_)
    ));
}
#[test]
fn a_compiled_constant_fixes_the_type_for_push_and_decide() {
    let store = Arc::new(Store::new(4).unwrap());
    let mut builder = Validator::builder(store.clone());
    builder
        .add_rule(forbid_send(atom(
            "action",
            Comparison::Eq,
            Pattern::constant("read"),
        )))
        .unwrap();
    let mut history = History::new(store.clone()).unwrap();
    let bad = Record::new([("action", Value::int(1))]);
    let expected = HistoryError::FieldType {
        field: "action".into(),
        expected: Ty::Str,
        found: Ty::Int,
    };
    assert_eq!(history.push(bad.clone()), Err(expected.clone()));
    assert!(history.is_empty());
    let mut validator = builder.finish().unwrap();
    assert_eq!(validator.permits(&bad), Err(expected.clone()));
    assert_eq!(validator.check(Request::new(bad, ())), Err(expected));
    assert!(validator.history().is_empty());
    assert_eq!(store.fields(), [("action".into(), Some(Ty::Str))]);
}
#[test]
fn record_input_errors_leave_history_unchanged() {
    let mut history = History::new(Arc::new(Store::new(2).unwrap())).unwrap();
    assert_eq!(
        history.push(Record::new([
            ("a", Value::int(1)),
            ("b", Value::int(2)),
            ("c", Value::int(3))
        ])),
        Err(HistoryError::FieldCapacity {
            field: "c".into(),
            capacity: 2
        })
    );
    assert_eq!(
        history.push(Record::new([("a", Value::int(1)), ("a", Value::int(2))])),
        Err(HistoryError::DuplicateField { field: "a".into() })
    );
    assert!(history.is_empty());
}
#[test]
fn ill_typed_constants_fail_compilation_in_source_order() {
    let mut builder = Validator::builder(Arc::new(Store::new(4).unwrap()));
    let rule = forbid_send(T::and([
        atom("size", Comparison::Eq, Pattern::constant(3)),
        atom("size", Comparison::Eq, Pattern::constant("big")),
    ]));
    assert_eq!(
        builder.add_rule(rule).err(),
        Some(CompileError::FieldType {
            field: "size".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
}
#[test]
fn empty_policy_still_checks_retained_types_after_rollback() {
    let mut validator = Validator::builder(Arc::new(Store::new(4).unwrap()))
        .finish()
        .unwrap();
    let empty = validator.checkpoint();
    assert!(
        validator
            .check(Request::new(Record::new([("x", Value::int(1))]), ()))
            .unwrap()
            .is_grant()
    );
    validator.rollback(empty).unwrap();
    let bad = text(&[("x", "s")]);
    assert_eq!(
        validator.permits(&bad),
        Err(HistoryError::FieldType {
            field: "x".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    assert!(validator.history().is_empty());
}

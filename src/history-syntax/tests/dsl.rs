use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value,
};

fn head() -> Head {
    Head::new([
        ("principal", Pattern::variable("actor")),
        ("resource", Pattern::variable("document")),
        ("action", Pattern::constant("edit")),
    ])
}

fn action(value: &str) -> RegexExpr {
    RegexExpr::test(TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new("action", Pattern::constant(value)),
    ))
}

#[test]
fn named_heads_sort_without_losing_bindings() {
    let rule = Rule::new(RuleMode::Require, head(), action("read"));
    assert_eq!(rule.mode, RuleMode::Require);
    assert_eq!(
        rule.head.fields(),
        &[
            ("action".into(), Pattern::Constant(Value::str("edit"))),
            ("principal".into(), Pattern::Variable("actor".into())),
            ("resource".into(), Pattern::Variable("document".into())),
        ]
    );
    assert_eq!(rule.tail, action("read"));
}

#[test]
fn records_keep_duplicate_order_and_distinguish_absence() {
    let record = Record::new([
        ("size", Value::int(0)),
        ("action", Value::str("edit")),
        ("size", Value::int(3)),
    ]);
    assert_eq!(record.get("size"), Some(&Value::int(0)));
    assert_eq!(record.get("owner"), None);
    assert_eq!(record.fields()[2], ("size".into(), Value::int(3)));
    assert_eq!(record.to_string(), r#"{action: "edit", size: 0, size: 3}"#);
}

#[test]
fn byte_keys_keep_the_tag_and_entire_payload() {
    let text = Value::str("\0é");
    assert_eq!(text.ty(), Ty::Str);
    assert_eq!(text.to_bytes(), [0, 0, 0xc3, 0xa9]);
    for i in [i64::MIN, -257, 0, i64::MAX] {
        let n = Value::int(i);
        assert_eq!(n.ty(), Ty::Int);
        let bytes = n.to_bytes();
        assert_eq!(bytes.first(), Some(&1));
        assert_eq!(&bytes[1..], &i.to_be_bytes());
    }
}

#[test]
fn comparisons_and_atoms_preserve_field_identity() {
    assert_eq!(!Comparison::Eq, Comparison::Neq);
    assert_eq!(!Comparison::Neq, Comparison::Eq);
    let actor = AtomPattern::new("principal", Pattern::constant(1));
    let file = AtomPattern::new("resource", Pattern::constant(1));
    assert_ne!(actor, file);
}

#[test]
fn boolean_constructors_retain_empty_operators_and_iterator_order() {
    use TestExpr as T;
    assert_eq!(T::true_test(), T::True);
    assert_eq!(T::false_test(), T::False);
    assert_eq!(T::and([]), T::And(vec![]));
    assert_eq!(T::or([]), T::Or(vec![]));
    assert_eq!(T::and([T::True, T::False]), T::And(vec![T::True, T::False]));
    assert_eq!(T::or([T::False, T::True]), T::Or(vec![T::False, T::True]));
}

#[test]
fn regex_constructors_keep_whole_word_complement_and_concat_order() {
    use RegexExpr as R;
    assert_eq!(R::empty(), R::Empty);
    assert_eq!(R::all(), R::All);
    assert_eq!(R::epsilon(), R::Epsilon);
    assert_eq!(R::concat([]), R::Concat(vec![]));
    assert_eq!(R::union([]), R::Union(vec![]));
    assert_eq!(R::intersect([]), R::Intersect(vec![]));
    let pair = || [action("read"), action("edit")];
    assert_eq!(R::concat(pair()), R::Concat(pair().into()));
    assert_ne!(R::concat(pair()), R::concat(pair().into_iter().rev()));
    assert_eq!(R::star(action("read")), R::Star(Box::new(action("read"))));
    assert_eq!(
        R::complement(action("read")),
        R::Not(Box::new(action("read")))
    );
    assert_eq!(R::union(pair()), R::Union(pair().into()));
    assert_eq!(R::intersect(pair()), R::Intersect(pair().into()));
}

#[test]
fn conversions_use_the_callers_actual_conversion() {
    struct Offset(i64);
    impl From<Offset> for Value {
        fn from(value: Offset) -> Value {
            Value::int(value.0 + 10)
        }
    }
    assert_eq!(
        Pattern::constant(Offset(3)),
        Pattern::Constant(Value::int(13))
    );
}

#[test]
fn iterative_disposal_handles_deep_owned_trees() {
    let mut tail = RegexExpr::epsilon();
    for _ in 0..4096 {
        tail = RegexExpr::complement(tail);
    }
    Rule::new(RuleMode::Require, head(), tail).dispose();
    let mut test = TestExpr::true_test();
    for _ in 0..4096 {
        test = TestExpr::and([test]);
    }
    Rule::new(RuleMode::Require, head(), RegexExpr::test(test)).dispose();
}

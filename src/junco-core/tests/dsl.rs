use history_syntax::{
    AtomPattern, Comparison, Component, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr,
    Ty, Value,
};
use junco_core::scope::VariableScope;
use junco_core::{CompileError, FieldResolver, Grant, HistoryError, Request};

#[derive(Default)]
struct Fields(Vec<(String, Option<Ty>)>);

impl FieldResolver for Fields {
    fn capacity(&self) -> usize {
        3
    }

    fn resolve(&mut self, field: &str, ty: Option<Ty>) -> Result<Component, HistoryError> {
        if let Some((i, (_, known))) = self.0.iter_mut().enumerate().find(|(_, (f, _))| f == field)
        {
            if let (Some(expected), Some(found)) = (*known, ty)
                && expected != found
            {
                return Err(HistoryError::FieldType {
                    field: field.into(),
                    expected,
                    found,
                });
            }
            *known = known.or(ty);
            return Ok(Component::new(i));
        }
        let index = self.0.len();
        if index == self.capacity() {
            return Err(HistoryError::FieldCapacity {
                field: field.into(),
                capacity: self.capacity(),
            });
        }
        self.0.push((field.into(), ty));
        Ok(Component::new(index))
    }
}

fn head() -> Head {
    Head::new([
        ("principal", Pattern::variable("actor")),
        ("action", Pattern::constant(2)),
        ("resource", Pattern::variable("document")),
    ])
}

fn atom(field: &str, cmp: Comparison, pattern: Pattern) -> TestExpr {
    TestExpr::atom(cmp, AtomPattern::new(field, pattern))
}

fn action(value: i64) -> RegexExpr {
    RegexExpr::test(atom("action", Comparison::Eq, Pattern::constant(value)))
}

#[test]
fn borrowed_scope_binds_same_coordinate_and_rejects_cross_domain_reuse() {
    let mut scope = VariableScope::new(3);
    scope.bind(Component(0), "actor").unwrap();
    scope.bind(Component(1), "operation").unwrap();
    scope.bind(Component(2), "document").unwrap();
    scope.bind(Component(0), "actor").unwrap();
    assert_eq!(scope.resolve(Component(0), "actor"), Ok(Component(0)));
    assert_eq!(scope.resolve(Component(1), "operation"), Ok(Component(1)));
    assert_eq!(scope.resolve(Component(2), "document"), Ok(Component(2)));
    assert_eq!(
        scope.bind(Component(2), "actor"),
        Err(CompileError::VariableFieldConflict {
            name: "actor".into(),
        })
    );
    assert_eq!(scope.name(Component(2)), Some("document"));
    assert_eq!(
        scope.resolve(Component(2), "actor"),
        Err(CompileError::UnboundVariable {
            name: "actor".into(),
        })
    );
    assert_eq!(
        scope.resolve(Component(0), "missing"),
        Err(CompileError::UnboundVariable {
            name: "missing".into(),
        })
    );
}

#[test]
fn request_and_grant_preserve_event_and_opaque_metadata() {
    let event = Record::new([("payload", Value::int(99))]);
    let request = Request::new(event.clone(), String::from("opaque"));
    let grant = Grant {
        event: request.event,
        metadata: request.metadata,
    };
    assert_eq!(grant.event, event);
    assert_eq!(grant.metadata, "opaque");
}

fn flatten(rule: &Rule) -> Result<junco_core::flat::FlatRule<Value>, CompileError> {
    junco_core::flatten_rule(
        rule,
        &mut Fields::default(),
        &mut junco_core::limits::Unmetered,
        &mut junco_core::observation::ObservationWorld,
    )
}

#[test]
fn flattening_resolves_names_and_requires_presence_for_disequality() {
    use junco_core::flat::{FlatHead, FlatRegex, FlatTerm, FlatTest};
    let rule = Rule::new(
        RuleMode::Forbid,
        head(),
        RegexExpr::test(TestExpr::and([
            atom("principal", Comparison::Eq, Pattern::variable("actor")),
            atom("resource", Comparison::Neq, Pattern::variable("document")),
            atom("action", Comparison::Eq, Pattern::constant(1)),
        ])),
    );
    let flat = flatten(&rule).unwrap();
    assert_eq!(flat.mode, RuleMode::Forbid);
    assert_eq!(
        flat.source.head,
        vec![
            FlatHead::Constant(Value::int(2)),
            FlatHead::Bind,
            FlatHead::Bind
        ]
    );
    assert_eq!(
        flat.source.tests,
        vec![
            FlatTest::Atom {
                field: Component(1),
                term: FlatTerm::Variable(Component(1)),
                positive: true
            },
            FlatTest::Atom {
                field: Component(2),
                term: FlatTerm::Variable(Component(2)),
                positive: false
            },
            FlatTest::Atom {
                field: Component(2),
                term: FlatTerm::Absent,
                positive: false,
            },
            FlatTest::And(vec![1, 2]),
            FlatTest::Atom {
                field: Component(0),
                term: FlatTerm::Constant(Value::int(1)),
                positive: true
            },
            FlatTest::And(vec![0, 3, 4]),
        ]
    );
    assert_eq!(flat.source.regexes, vec![FlatRegex::Test(5)]);
    assert_eq!(flat.source.root, 0);
    assert_eq!(flat.source.validate(), Ok(()));
}

#[test]
fn flattening_reports_scope_errors_without_consuming_the_rule() {
    let unbound = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::test(atom(
            "principal",
            Comparison::Eq,
            Pattern::variable("missing"),
        )),
    );
    assert_eq!(
        flatten(&unbound),
        Err(CompileError::UnboundVariable {
            name: "missing".into()
        })
    );
    let wrong_coordinate = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::test(atom("resource", Comparison::Eq, Pattern::variable("actor"))),
    );
    assert_eq!(
        flatten(&wrong_coordinate),
        Err(CompileError::UnboundVariable {
            name: "actor".into()
        })
    );
    let conflicting_head = Rule::new(
        RuleMode::Require,
        Head::new([
            ("a", Pattern::variable("same")),
            ("b", Pattern::variable("same")),
        ]),
        RegexExpr::empty(),
    );
    assert_eq!(
        flatten(&conflicting_head),
        Err(CompileError::VariableFieldConflict {
            name: "same".into()
        })
    );
    assert_eq!(unbound.mode, RuleMode::Require);
    assert_eq!(wrong_coordinate.head, head());
    unbound.dispose();
    wrong_coordinate.dispose();
    conflicting_head.dispose();
}

#[test]
fn flattening_keeps_empty_identities_complement_and_concat_source_order() {
    use junco_core::flat::{FlatRegex, FlatTest};
    let rule = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::concat([
            RegexExpr::test(TestExpr::and([])),
            RegexExpr::test(TestExpr::or([])),
            RegexExpr::concat([]),
            RegexExpr::union([]),
            RegexExpr::intersect([]),
            RegexExpr::complement(RegexExpr::epsilon()),
            RegexExpr::star(RegexExpr::all()),
            RegexExpr::empty(),
        ]),
    );
    let flat = flatten(&rule).unwrap();
    assert_eq!(
        flat.source.tests,
        vec![FlatTest::And(vec![]), FlatTest::Or(vec![])]
    );
    assert_eq!(
        flat.source.regexes,
        vec![
            FlatRegex::Test(0),
            FlatRegex::Test(1),
            FlatRegex::Concat(vec![]),
            FlatRegex::Union(vec![]),
            FlatRegex::Intersect(vec![]),
            FlatRegex::Epsilon,
            FlatRegex::Complement(5),
            FlatRegex::All,
            FlatRegex::Star(7),
            FlatRegex::Empty,
            FlatRegex::Concat(vec![0, 1, 2, 3, 4, 6, 8, 9]),
        ]
    );
    assert_eq!(flat.source.root, 10);
    assert_eq!(flat.source.validate(), Ok(()));
    let ordered = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::concat([action(1), action(2)]),
    );
    let reversed = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::concat([action(2), action(1)]),
    );
    assert_ne!(flatten(&ordered).unwrap(), flatten(&reversed).unwrap());
}

#[test]
fn empty_and_sparse_heads_leave_unmentioned_coordinates_unconstrained() {
    use junco_core::flat::FlatHead;
    let empty = Rule::new(RuleMode::Forbid, Head(vec![]), action(1));
    let mut registry = Fields::default();
    let mut compile = |rule: &Rule| {
        junco_core::flatten_rule(
            rule,
            &mut registry,
            &mut junco_core::limits::Unmetered,
            &mut junco_core::observation::ObservationWorld,
        )
    };
    assert_eq!(compile(&empty).unwrap().source.head, vec![FlatHead::Any; 3]);
    let sparse = Rule::new(
        RuleMode::Forbid,
        Head::new([("resource", Pattern::variable("r"))]),
        action(1),
    );
    assert_eq!(
        compile(&sparse).unwrap().source.head,
        vec![FlatHead::Any, FlatHead::Bind, FlatHead::Any]
    );
}

#[test]
fn deep_borrowed_lowering_keeps_success_and_failure_teardown_iterative() {
    let mut valid = RegexExpr::epsilon();
    let mut invalid = RegexExpr::test(atom(
        "principal",
        Comparison::Eq,
        Pattern::variable("missing"),
    ));
    for _ in 0..4096 {
        valid = RegexExpr::complement(valid);
        invalid = RegexExpr::star(invalid);
    }
    let valid = Rule::new(RuleMode::Require, head(), valid);
    let invalid = Rule::new(RuleMode::Require, head(), invalid);
    let flat = flatten(&valid).unwrap();
    assert_eq!(flat.source.regexes.len(), 4097);
    assert_eq!(flat.source.root, 4096);
    assert_eq!(
        flatten(&invalid),
        Err(CompileError::UnboundVariable {
            name: "missing".into()
        })
    );
    valid.dispose();
    invalid.dispose();
}

#[test]
fn lowering_counts_all_regex_constructors_per_rule() {
    use junco_core::limits::{LimitError, Limits};

    struct Cap(u64);
    impl Limits for Cap {
        fn rlimit(&self) -> Option<u64> {
            Some(self.0)
        }
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
    }

    let rule = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::concat([action(1), action(2), action(3)]),
    );
    let mut fields = Fields::default();
    let mut compile = |cap: &mut Cap| {
        junco_core::flatten_rule(
            &rule,
            &mut fields,
            cap,
            &mut junco_core::observation::ObservationWorld,
        )
    };
    let mut four = Cap(4);
    for _ in 0..2 {
        assert_eq!(compile(&mut four).unwrap().source.regexes.len(), 4);
    }
    assert_eq!(
        compile(&mut Cap(3)),
        Err(CompileError::Runtime(HistoryError::Limit(
            LimitError::ResourceLimitExceeded { used: 3, limit: 3 }
        )))
    );
}

#[test]
fn lowering_propagates_resource_errors_without_consuming_source() {
    use junco_core::limits::{LimitError, Limits};
    use junco_core::{HistoryError, flatten_rule};
    struct Exhausted;
    impl Limits for Exhausted {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Err(LimitError::MemoryLimitExceeded { usage: 2, limit: 1 })
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            self.checkpoint()
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            self.checkpoint()
        }
    }
    let rule = Rule::new(RuleMode::Require, head(), action(1));
    let result = flatten_rule(
        &rule,
        &mut Fields::default(),
        &mut Exhausted,
        &mut junco_core::observation::ObservationWorld,
    );
    assert_eq!(
        result,
        Err(CompileError::Runtime(HistoryError::Limit(
            LimitError::MemoryLimitExceeded { usage: 2, limit: 1 }
        )))
    );
    assert_eq!(rule.tail, action(1));
    rule.dispose();
}

#[test]
fn flattening_boolean_leaves_and_nested_operands_keep_postorder() {
    use junco_core::flat::{FlatRegex, FlatTest};
    let rule = Rule::new(
        RuleMode::Require,
        head(),
        RegexExpr::test(TestExpr::or([
            TestExpr::and([TestExpr::true_test(), TestExpr::false_test()]),
            TestExpr::true_test(),
        ])),
    );
    let flat = flatten(&rule).unwrap();
    assert_eq!(
        flat.source.tests,
        vec![
            FlatTest::Bool(true),
            FlatTest::Bool(false),
            FlatTest::And(vec![0, 1]),
            FlatTest::Bool(true),
            FlatTest::Or(vec![2, 3])
        ]
    );
    assert_eq!(flat.source.regexes, vec![FlatRegex::Test(4)]);
    assert_eq!(flat.source.validate(), Ok(()));
}

#[test]
fn duplicate_fields_type_conflicts_and_capacity_are_distinct() {
    let duplicate = Head::new([("x", Pattern::constant(1)), ("x", Pattern::constant(1))]);
    assert_eq!(
        flatten(&Rule::new(RuleMode::Forbid, duplicate, RegexExpr::all())),
        Err(CompileError::DuplicateHeadField { field: "x".into() })
    );
    let conflict = RegexExpr::test(TestExpr::and([
        atom("size", Comparison::Eq, Pattern::constant(3)),
        atom("size", Comparison::Eq, Pattern::constant("big")),
    ]));
    assert_eq!(
        flatten(&Rule::new(RuleMode::Forbid, Head(vec![]), conflict)),
        Err(CompileError::FieldType {
            field: "size".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    let full = Rule::new(
        RuleMode::Forbid,
        head(),
        RegexExpr::test(atom("label", Comparison::Eq, Pattern::constant("secret"))),
    );
    assert_eq!(
        flatten(&full),
        Err(CompileError::FieldCapacity {
            field: "label".into(),
            capacity: 3
        })
    );
}

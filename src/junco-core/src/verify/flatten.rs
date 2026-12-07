//! Structural and semantic clients of the actual iterative owned-source lowering.

use crate::compile::{
    FieldResolver, RegistryView, field_at_coord, registry_extends, registry_names, registry_ty,
    registry_wf,
};
use crate::errors::CompileError;
use crate::flat::verify as flat;
use crate::flat::{FlatHead, FlatRegex, FlatRule, FlatTerm, FlatTest};
use crate::flatten::Work;
use crate::limits::Limits;
use crate::observation::ObservationWorld;
use crate::scope::VariableScope;
use crate::spec::semantics as dsl;
use history_syntax::spec::records::*;
use history_syntax::{Component, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value};
use vstd::prelude::*;

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

pub open spec fn head_slot_represents(slot: FlatHead<Value>, pat: PatternView) -> bool {
    match (slot, pat) {
        (FlatHead::Constant(a), PatternView::Constant(b)) => a@ == b,
        (FlatHead::Bind, PatternView::Variable(_)) => true,
        _ => false,
    }
}

pub open spec fn slot_for(flat: Seq<FlatHead<Value>>, fields: RegistryView, i: int, row: (FieldView,PatternView)) -> bool {
    0 <= i < fields.len() && fields[i].0 == row.0 && head_slot_represents(flat[i],row.1)
}

pub open spec fn row_installed(row: (FieldView,PatternView), fields: RegistryView) -> bool {
    registry_names(fields).contains(row.0) && match row.1 {
        PatternView::Constant(v) => registry_ty(fields).contains_key(row.0) && registry_ty(fields)[row.0] == value_ty(v), _ => true,
    }
}

pub open spec fn installed(rows: HeadView, fields: RegistryView) -> bool {
    forall|row| #[trigger] rows.contains(row) ==> row_installed(row,fields)
}

pub open spec fn row_has_slot(flat: Seq<FlatHead<Value>>, fields: RegistryView, row: (FieldView,PatternView)) -> bool {
    exists|i:int| #[trigger] slot_for(flat,fields,i,row)
}

pub open spec fn head_covered(flat: Seq<FlatHead<Value>>, head: HeadView, fields: RegistryView) -> bool {
    forall|j: int| #![trigger head[j]] 0 <= j < head.len() ==> row_has_slot(flat,fields,head[j])
}

pub open spec fn no_extra_slots(flat: Seq<FlatHead<Value>>, head: HeadView, fields: RegistryView) -> bool {
    forall|i: int| 0 <= i < flat.len() && !(#[trigger] flat[i] is Any) ==>
        exists|j: int| 0 <= j < head.len() && slot_for(flat,fields,i,head[j])
}

/// Both directions matter: sparse source heads leave every other capacity slot unconstrained.
pub open spec fn head_represents(flat: Seq<FlatHead<Value>>, head: HeadView, fields: RegistryView) -> bool {
    registry_wf(fields, flat.len()) && installed(head, fields)
        && head_covered(flat,head,fields) && no_extra_slots(flat,head,fields)
}

pub open spec fn scope_matches(scope: VariableScope<'_>, head: HeadView, fields: RegistryView) -> bool {
    &&& scope.wf()
    &&& forall|i: int, x: FieldView| 0 <= i < scope.arity_spec() ==>
        (#[trigger] scope.has_name(Component(i as u8), x) <==>
        i < fields.len() && head.contains((fields[i].0, PatternView::Variable(x))))
}

pub open spec fn atom_term_represents(field: Component, term: FlatTerm<Value>, atom: AtomView,
    head: HeadView, fields: RegistryView) -> bool {
    field_at_coord(fields, field, atom.field) && match (term, atom.pattern) {
        (FlatTerm::Constant(a), PatternView::Constant(b)) => a@ == b
            && fields[field.0 as int].1 == Some(value_ty(b)),
        (FlatTerm::Variable(bound), PatternView::Variable(name)) => bound == field
            && dsl::head_pattern(head, atom.field) == Some(PatternView::Variable(name)),
        _ => false,
    }
}

#[verifier::opaque]
pub open spec fn test_operands<C>(node: FlatTest<C>) -> Seq<u32> {
    match node { FlatTest::And(ids) | FlatTest::Or(ids) => ids@, _ => Seq::empty() }
}

#[verifier::opaque]
pub open spec fn regex_operands(node: FlatRegex) -> Seq<u32> {
    match node { FlatRegex::Concat(ids) | FlatRegex::Union(ids) | FlatRegex::Intersect(ids) => ids@, _ => Seq::empty() }
}

pub proof fn lemma_test_operands<C>(node: FlatTest<C>)
    ensures test_operands(node) == match node { FlatTest::And(ids) | FlatTest::Or(ids) => ids@, _ => Seq::empty() },
{ reveal(test_operands); }

pub proof fn lemma_regex_operands(node: FlatRegex)
    ensures regex_operands(node) == match node {
        FlatRegex::Concat(ids) | FlatRegex::Union(ids) | FlatRegex::Intersect(ids) => ids@, _ => Seq::empty(),
    },
{ reveal(regex_operands); }

/// This is a structural relation, not the semantic equivalence that the bridge must prove.
pub open spec fn test_represents(tests: Seq<FlatTest<Value>>, id: nat,
    source: TestView, head: HeadView, fields: RegistryView) -> bool
    decreases source,
{
    id < tests.len() && dsl::test_scoped(source, head) && match source {
        TestView::True => tests[id as int] == FlatTest::Bool(true),
        TestView::False => tests[id as int] == FlatTest::Bool(false),
        TestView::Atom { comparison, pattern } => match comparison {
            history_syntax::Comparison::Eq => match tests[id as int] {
                FlatTest::Atom { field, term, positive } => positive && atom_term_represents(field, term, pattern, head, fields),
                _ => false,
            },
            history_syntax::Comparison::Neq => match tests[id as int] {
                FlatTest::And(ids) => ids@.len() == 2 && flat::references_before(ids@, id)
                    && match tests[ids@[0] as int] {
                        FlatTest::Atom { field, term, positive } => !positive && atom_term_represents(field, term, pattern, head, fields)
                            && tests[ids@[1] as int] == (FlatTest::Atom { field, term: FlatTerm::Absent, positive: false }),
                        _ => false,
                    },
                _ => false,
            },
        },
        TestView::And(children) | TestView::Or(children) => {
            let ids = test_operands(tests[id as int]);
            ((source is And && tests[id as int] is And) || (source is Or && tests[id as int] is Or))
                && children.len() == ids.len() && flat::references_before(ids, id)
                && forall|i: int| #![trigger ids[i]] 0 <= i < children.len() ==>
                    test_represents(tests, ids[i] as nat, children[i], head, fields)
        },
    }
}

pub open spec fn regex_represents(tests: Seq<FlatTest<Value>>, regexes: Seq<FlatRegex>, id: nat,
    source: RegexView, head: HeadView, fields: RegistryView) -> bool
    decreases source,
{
    id < regexes.len() && dsl::regex_scoped(source, head) && match source {
        RegexView::Empty => regexes[id as int] is Empty,
        RegexView::All => regexes[id as int] is All,
        RegexView::Epsilon => regexes[id as int] is Epsilon,
        RegexView::Test(test) => match regexes[id as int] {
            FlatRegex::Test(test_id) => test_represents(tests, test_id as nat, test, head, fields),
            _ => false,
        },
        RegexView::Concat(children) | RegexView::Union(children) | RegexView::Intersect(children) => {
            let ids = regex_operands(regexes[id as int]);
            ((source is Concat && regexes[id as int] is Concat)
                || (source is Union && regexes[id as int] is Union)
                || (source is Intersect && regexes[id as int] is Intersect))
                && children.len() == ids.len() && flat::references_before(ids, id)
                && forall|i: int| #![trigger ids[i]] 0 <= i < children.len() ==>
                    regex_represents(tests, regexes, ids[i] as nat, children[i], head, fields)
        },
        RegexView::Star(child) | RegexView::Not(child) =>
            ((source is Star && regexes[id as int] is Star) || (source is Not && regexes[id as int] is Complement))
            && match regexes[id as int] {
                FlatRegex::Star(child_id) | FlatRegex::Complement(child_id) => child_id < id
                    && regex_represents(tests, regexes, child_id as nat, *child, head, fields),
                _ => false,
            },
    }
}

pub open spec fn flattened(rule: Rule, flat_rule: FlatRule<Value>, fields: RegistryView) -> bool {
    flat_rule.mode == rule.mode && flat::structural_wf(flat_rule.source)
        && dsl::head_scoped(rule.head@) && head_represents(flat_rule.source.head@, rule.head@, fields)
        && regex_represents(flat_rule.source.tests@, flat_rule.source.regexes@,
            flat_rule.source.root as nat, rule.tail@, rule.head@, fields)
        && forall|i: int| 0 <= i < flat_rule.source.tests@.len()
            ==> flat_test_within(#[trigger] flat_rule.source.tests@[i], rule.tail@, fields)
}

pub open spec fn test_views(children: Seq<TestExpr>) -> Seq<TestView> {
    children.map(|i: int, child: TestExpr| child@)
}
pub open spec fn regex_views(children: Seq<RegexExpr>) -> Seq<RegexView> {
    children.map(|i: int, child: RegexExpr| child@)
}

pub open spec fn result_stacks(tests: Seq<FlatTest<Value>>, regexes: Seq<FlatRegex>,
    test_ids: Seq<u32>, regex_ids: Seq<u32>, test_sources: Seq<TestView>, regex_sources: Seq<RegexView>,
    head: HeadView, fields: RegistryView) -> bool
{
    test_ids.len() == test_sources.len() && regex_ids.len() == regex_sources.len()
        && (forall|i: int| 0 <= i < test_ids.len() ==>
            #[trigger] test_represents(tests, test_ids[i] as nat, test_sources[i], head, fields))
        && (forall|i: int| 0 <= i < regex_ids.len() ==>
            #[trigger] regex_represents(tests, regexes, regex_ids[i] as nat, regex_sources[i], head, fields))
}

/// Pending source visits inherit scope; finish frames retain that same source.
#[verifier::opaque]
pub(crate) open spec fn work_scoped(work: Seq<Work<'_>>, head: HeadView) -> bool {
    forall|i: int| 0 <= i < work.len() ==> match #[trigger] work[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => dsl::regex_scoped(source@, head),
        Work::Test(source) | Work::FinishTest(source, _) => dsl::test_scoped(source@, head),
    }
}

pub(crate) proof fn lemma_work_scoped_push<'a>(work: Seq<Work<'a>>,
    task: Work<'a>, head: HeadView)
    requires work_scoped(work, head), match task {
        Work::Regex(source) | Work::FinishRegex(source, _) => dsl::regex_scoped(source@, head),
        Work::Test(source) | Work::FinishTest(source, _) => dsl::test_scoped(source@, head),
    },
    ensures work_scoped(work.push(task), head),
{
    reveal(work_scoped);
    assert forall|i: int| 0 <= i < work.push(task).len() implies match #[trigger] work.push(task)[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => dsl::regex_scoped(source@, head),
        Work::Test(source) | Work::FinishTest(source, _) => dsl::test_scoped(source@, head),
    } by {
        if i < work.len() { assert(work.push(task)[i] == work[i]); }
        else { assert(i == work.len()); }
    }
}

pub(crate) proof fn lemma_work_scoped_pop(work: Seq<Work<'_>>, head: HeadView)
    requires work_scoped(work, head), work.len() > 0,
    ensures work_scoped(work.drop_last(), head), match work.last() {
        Work::Regex(source) | Work::FinishRegex(source, _) => dsl::regex_scoped(source@, head),
        Work::Test(source) | Work::FinishTest(source, _) => dsl::test_scoped(source@, head),
    },
{
    reveal(work_scoped);
    assert forall|i: int| 0 <= i < work.drop_last().len() implies match #[trigger] work.drop_last()[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => dsl::regex_scoped(source@, head),
        Work::Test(source) | Work::FinishTest(source, _) => dsl::test_scoped(source@, head),
    } by { assert(work.drop_last()[i] == work[i]); }
}

// ----- the constants a flattening may intern are the rule's (the analyzer's `known`) -----

pub open spec fn regex_constants_within(source: RegexView, tail: RegexView) -> bool {
    subrows(dsl::regex_occurrences(source), dsl::regex_occurrences(tail))
}

pub open spec fn test_constants_within(source: TestView, tail: RegexView) -> bool {
    subrows(dsl::test_occurrences(source), dsl::regex_occurrences(tail))
}

pub open spec fn subrows(a: HeadView, b: HeadView) -> bool {
    forall|row| #[trigger] a.contains(row) ==> b.contains(row)
}

pub open spec fn flat_test_within(test: FlatTest<Value>, tail: RegexView, fields: RegistryView) -> bool {
    match test {
        FlatTest::Atom { field, term: FlatTerm::Constant(value), .. } => field.0 < fields.len()
            && dsl::regex_occurrences(tail).contains((fields[field.0 as int].0, PatternView::Constant(value@))),
        _ => true,
    }
}

/// Every pending source is a sub-term of the tail (its constants are among the tail's).
#[verifier::opaque]
pub(crate) open spec fn work_within(work: Seq<Work<'_>>, tail: RegexView) -> bool {
    forall|i: int| 0 <= i < work.len() ==> match #[trigger] work[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => regex_constants_within(source@, tail),
        Work::Test(source) | Work::FinishTest(source, _) => test_constants_within(source@, tail),
    }
}

pub(crate) proof fn lemma_work_within_push<'a>(work: Seq<Work<'a>>,
    task: Work<'a>, tail: RegexView)
    requires work_within(work, tail), match task {
        Work::Regex(source) | Work::FinishRegex(source, _) => regex_constants_within(source@, tail),
        Work::Test(source) | Work::FinishTest(source, _) => test_constants_within(source@, tail),
    },
    ensures work_within(work.push(task), tail),
{
    reveal(work_within);
    assert forall|i: int| 0 <= i < work.push(task).len() implies match #[trigger] work.push(task)[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => regex_constants_within(source@, tail),
        Work::Test(source) | Work::FinishTest(source, _) => test_constants_within(source@, tail),
    } by {
        if i < work.len() { assert(work.push(task)[i] == work[i]); }
        else { assert(i == work.len()); }
    }
}

pub(crate) proof fn lemma_work_within_pop(work: Seq<Work<'_>>, tail: RegexView)
    requires work_within(work, tail), work.len() > 0,
    ensures work_within(work.drop_last(), tail), match work.last() {
        Work::Regex(source) | Work::FinishRegex(source, _) => regex_constants_within(source@, tail),
        Work::Test(source) | Work::FinishTest(source, _) => test_constants_within(source@, tail),
    },
{
    reveal(work_within);
    assert forall|i: int| 0 <= i < work.drop_last().len() implies match #[trigger] work.drop_last()[i] {
        Work::Regex(source) | Work::FinishRegex(source, _) => regex_constants_within(source@, tail),
        Work::Test(source) | Work::FinishTest(source, _) => test_constants_within(source@, tail),
    } by { assert(work.drop_last()[i] == work[i]); }
}

pub proof fn lemma_regex_children_within(children: Seq<RegexView>, source: RegexView, tail: RegexView)
    requires regex_constants_within(source, tail),
        source == RegexView::Concat(children) || source == RegexView::Union(children) || source == RegexView::Intersect(children),
    ensures forall|i: int| 0 <= i < children.len() ==> regex_constants_within(#[trigger] children[i], tail),
{
    let parts = children.map_values(|t:RegexView| dsl::regex_occurrences(t));
    crate::verify::dsl::lemma_regex_occurrences(source);
    match source { RegexView::Concat(_) | RegexView::Union(_) | RegexView::Intersect(_) => assert(dsl::regex_occurrences(source) =~= parts.flatten()), _=>{}, }
    assert forall|i: int| 0 <= i < children.len() implies regex_constants_within(#[trigger] children[i], tail) by {
        assert(parts[i] == dsl::regex_occurrences(children[i]));
        assert forall|row| #[trigger] parts[i].contains(row) implies dsl::regex_occurrences(tail).contains(row) by {
            crate::verify::dsl::lemma_flatten_contains(parts, row);
            assert(parts.flatten().contains(row));
            assert(dsl::regex_occurrences(source).contains(row));
        }
    }
}

pub proof fn lemma_test_children_within(children: Seq<TestView>, source: TestView, tail: RegexView)
    requires test_constants_within(source, tail), source == TestView::And(children) || source == TestView::Or(children),
    ensures forall|i: int| 0 <= i < children.len() ==> test_constants_within(#[trigger] children[i], tail),
{
    let parts = children.map_values(|t:TestView| dsl::test_occurrences(t));
    crate::verify::dsl::lemma_test_occurrences(source);
    match source { TestView::And(_) | TestView::Or(_) => assert(dsl::test_occurrences(source) =~= parts.flatten()), _=>{}, }
    assert forall|i: int| 0 <= i < children.len() implies test_constants_within(#[trigger] children[i], tail) by {
        assert(parts[i] == dsl::test_occurrences(children[i]));
        assert forall|row| #[trigger] parts[i].contains(row) implies dsl::regex_occurrences(tail).contains(row) by {
            crate::verify::dsl::lemma_flatten_contains(parts, row);
            assert(parts.flatten().contains(row));
            assert(dsl::test_occurrences(source).contains(row));
        }
    }
}

pub proof fn lemma_flattened_constants(rule: Rule, flat: FlatRule<Value>, fields: RegistryView)
    requires flattened(rule, flat, fields),
    ensures forall|f: Component, v: Value| #[trigger] crate::verify::encoding::source_constant(flat.source, f, v)
        ==> f.0 < fields.len() && dsl::rule_constants(rule@).contains((fields[f.0 as int].0,v@)),
{
    assert forall|f: Component, v: Value| #[trigger] crate::verify::encoding::source_constant(flat.source, f, v)
        implies f.0 < fields.len() && dsl::rule_constants(rule@).contains((fields[f.0 as int].0,v@)) by {
        let source = flat.source;
        let row = (fields[f.0 as int].0, PatternView::Constant(v@));
        if exists|i: int| 0 <= i < source.head@.len() && crate::verify::encoding::field_at(i) == f
            && (#[trigger] source.head@[i]) == FlatHead::Constant(v) {
            let i = choose|i: int| 0 <= i < source.head@.len() && crate::verify::encoding::field_at(i) == f
                && (#[trigger] source.head@[i]) == FlatHead::Constant(v);
            assert(i == f.0);
            let j = choose|j:int| 0 <= j < rule.head@.len() && slot_for(source.head@,fields,i,rule.head@[j]);
            assert(rule.head@[j] == row);
            assert(dsl::rule_occurrences(rule@)[j] == row);
        } else {
            let i = choose|i: int| 0 <= i < source.tests@.len() && match #[trigger] source.tests@[i] {
                FlatTest::Atom { field: f2, term: FlatTerm::Constant(v2), .. } => f2 == f && v2 == v,
                _ => false,
            };
            assert(flat_test_within(source.tests@[i], rule.tail@, fields));
            let j = dsl::regex_occurrences(rule.tail@).index_of(row);
            assert(dsl::rule_occurrences(rule@)[rule.head@.len() + j] == row);
        }
        crate::verify::dsl::lemma_occurrence_constant(dsl::rule_occurrences(rule@), row.0, v@);
    }
}

/// Erased continuation interpreter: visits contribute original views; finish frames check order.
/// It neither evaluates policies nor reconstructs any executable source tree.
#[verifier::opaque]
pub(crate) open spec fn run_work(work: Seq<Work<'_>>, tests: Seq<TestView>, regexes: Seq<RegexView>)
    -> Option<(Seq<TestView>, Seq<RegexView>)>
    decreases work.len(),
{
    if work.len() == 0 { Some((tests, regexes)) }
    else {
        let rest = work.drop_last();
        match work.last() {
            Work::Regex(source) => run_work(rest, tests, regexes.push(source@)),
            Work::Test(source) => run_work(rest, tests.push(source@), regexes),
            Work::FinishTest(source, start) => match source@ {
                TestView::And(children) | TestView::Or(children) =>
                    if start <= tests.len() && tests.subrange(start as int, tests.len() as int) == children {
                        run_work(rest, tests.take(start as int).push(source@), regexes)
                    } else { None },
                _ => None,
            },
            Work::FinishRegex(source, start) => match source@ {
                RegexView::Test(child) =>
                    if tests.len() == start + 1 && tests[start as int] == child {
                        run_work(rest, tests.take(start as int), regexes.push(source@))
                    } else { None },
                RegexView::Star(child) | RegexView::Not(child) =>
                    if regexes.len() == start + 1 && regexes[start as int] == *child {
                        run_work(rest, tests, regexes.take(start as int).push(source@))
                    } else { None },
                RegexView::Concat(children) | RegexView::Union(children) | RegexView::Intersect(children) =>
                    if start <= regexes.len() && regexes.subrange(start as int, regexes.len() as int) == children {
                        run_work(rest, tests, regexes.take(start as int).push(source@))
                    } else { None },
                _ => None,
            },
        }
    }
}

/// A successful continuation fixes the next frame's operands and successor stacks.
pub(crate) proof fn lemma_run_work_step(work: Seq<Work<'_>>,
    tests: Seq<TestView>, regexes: Seq<RegexView>)
    requires work.len() > 0, run_work(work, tests, regexes) is Some,
    ensures match work.last() {
        Work::Regex(source) => run_work(work.drop_last(), tests, regexes.push(source@))
            == run_work(work, tests, regexes),
        Work::Test(source) => run_work(work.drop_last(), tests.push(source@), regexes)
            == run_work(work, tests, regexes),
        Work::FinishTest(source, start) => match source@ {
            TestView::And(children) | TestView::Or(children) => start <= tests.len()
                && tests.subrange(start as int, tests.len() as int) == children
                && run_work(work.drop_last(), tests.take(start as int).push(source@), regexes)
                    == run_work(work, tests, regexes),
            _ => false,
        },
        Work::FinishRegex(source, start) => match source@ {
            RegexView::Test(child) => tests.len() == start + 1 && tests[start as int] == child
                && run_work(work.drop_last(), tests.take(start as int), regexes.push(source@))
                    == run_work(work, tests, regexes),
            RegexView::Star(child) | RegexView::Not(child) => regexes.len() == start + 1
                && regexes[start as int] == *child
                && run_work(work.drop_last(), tests, regexes.take(start as int).push(source@))
                    == run_work(work, tests, regexes),
            RegexView::Concat(children) | RegexView::Union(children) | RegexView::Intersect(children) =>
                start <= regexes.len()
                && regexes.subrange(start as int, regexes.len() as int) == children
                && run_work(work.drop_last(), tests, regexes.take(start as int).push(source@))
                    == run_work(work, tests, regexes),
            _ => false,
        },
    },
{
    reveal_with_fuel(run_work, 1);
}

pub(crate) proof fn lemma_finish_test<'a>(work: Seq<Work<'a>>, source: &'a TestExpr, start: usize,
    tests: Seq<TestView>, regexes: Seq<RegexView>, children: Seq<TestView>, head: HeadView,
    tail: RegexView)
    requires start == tests.len(), source@ == TestView::And(children) || source@ == TestView::Or(children),
    ensures run_work(work.push(Work::FinishTest(source, start)), tests + children, regexes)
        == run_work(work, tests.push(source@), regexes),
        work_scoped(work, head) && dsl::test_scoped(source@, head) ==>
            work_scoped(work.push(Work::FinishTest(source, start)), head)
            && (forall|i: int| 0 <= i < children.len() ==> dsl::test_scoped(#[trigger] children[i], head)),
        work_within(work, tail) && test_constants_within(source@, tail) ==>
            work_within(work.push(Work::FinishTest(source, start)), tail)
            && (forall|i: int| 0 <= i < children.len() ==> test_constants_within(#[trigger] children[i], tail)),
{
    hide(dsl::test_scoped);
    if work_scoped(work, head) && dsl::test_scoped(source@, head) {
        assert(forall|i: int| 0 <= i < children.len() ==> dsl::test_scoped(#[trigger] children[i], head)) by {
            reveal_with_fuel(dsl::test_scoped, 2);
            match source@ { TestView::And(xs) | TestView::Or(xs) => assert(xs == children), _=>{} }
        }
        lemma_work_scoped_push(work, Work::FinishTest(source, start), head);
    }
    if work_within(work, tail) && test_constants_within(source@, tail) {
        lemma_test_children_within(children, source@, tail);
        lemma_work_within_push(work, Work::FinishTest(source, start), tail);
    }
    let operands = tests + children;
    assert(operands.subrange(start as int, operands.len() as int) =~= children);
    assert(operands.take(start as int) =~= tests);
    assert(work.push(Work::FinishTest(source, start)).drop_last() =~= work);
    reveal_with_fuel(run_work, 2);
}

pub(crate) proof fn lemma_visit_test_regex<'a>(work: Seq<Work<'a>>, source: &'a RegexExpr, child: &'a TestExpr,
    start: usize, tests: Seq<TestView>, regexes: Seq<RegexView>, head: HeadView, tail: RegexView)
    requires start == tests.len(), source@ == RegexView::Test(child@),
    ensures run_work(work.push(Work::FinishRegex(source, start)).push(Work::Test(child)), tests, regexes)
        == run_work(work, tests, regexes.push(source@)),
        work_scoped(work, head) && dsl::regex_scoped(source@, head) ==>
            work_scoped(work.push(Work::FinishRegex(source, start)).push(Work::Test(child)), head),
        work_within(work, tail) && regex_constants_within(source@, tail) ==>
            work_within(work.push(Work::FinishRegex(source, start)).push(Work::Test(child)), tail),
{
    if work_scoped(work, head) && dsl::regex_scoped(source@, head) {
        reveal_with_fuel(dsl::regex_scoped, 1);
        lemma_work_scoped_push(work, Work::FinishRegex(source, start), head);
        lemma_work_scoped_push(work.push(Work::FinishRegex(source, start)), Work::Test(child), head);
    }
    if work_within(work, tail) && regex_constants_within(source@, tail) {
        lemma_work_within_push(work, Work::FinishRegex(source, start), tail);
        lemma_work_within_push(work.push(Work::FinishRegex(source, start)), Work::Test(child), tail);
    }
    let finish = work.push(Work::FinishRegex(source, start));
    let program = finish.push(Work::Test(child));
    assert(program.drop_last() =~= finish);
    assert(finish.drop_last() =~= work);
    assert(tests.push(child@).take(start as int) =~= tests);
    reveal_with_fuel(run_work, 3);
}

pub(crate) proof fn lemma_visit_unary_regex<'a>(work: Seq<Work<'a>>, source: &'a RegexExpr, child: &'a RegexExpr,
    start: usize, tests: Seq<TestView>, regexes: Seq<RegexView>, head: HeadView, tail: RegexView)
    requires start == regexes.len(), source@ == RegexView::Star(alloc::boxed::Box::new(child@))
        || source@ == RegexView::Not(alloc::boxed::Box::new(child@)),
    ensures run_work(work.push(Work::FinishRegex(source, start)).push(Work::Regex(child)), tests, regexes)
        == run_work(work, tests, regexes.push(source@)),
        work_scoped(work, head) && dsl::regex_scoped(source@, head) ==>
            work_scoped(work.push(Work::FinishRegex(source, start)).push(Work::Regex(child)), head),
        work_within(work, tail) && regex_constants_within(source@, tail) ==>
            work_within(work.push(Work::FinishRegex(source, start)).push(Work::Regex(child)), tail),
{
    if work_scoped(work, head) && dsl::regex_scoped(source@, head) {
        reveal_with_fuel(dsl::regex_scoped, 1);
        lemma_work_scoped_push(work, Work::FinishRegex(source, start), head);
        lemma_work_scoped_push(work.push(Work::FinishRegex(source, start)), Work::Regex(child), head);
    }
    if work_within(work, tail) && regex_constants_within(source@, tail) {
        lemma_work_within_push(work, Work::FinishRegex(source, start), tail);
        lemma_work_within_push(work.push(Work::FinishRegex(source, start)), Work::Regex(child), tail);
    }
    let finish = work.push(Work::FinishRegex(source, start));
    let program = finish.push(Work::Regex(child));
    assert(program.drop_last() =~= finish);
    assert(finish.drop_last() =~= work);
    assert(regexes.push(child@).take(start as int) =~= regexes);
    reveal_with_fuel(run_work, 3);
}

pub(crate) proof fn lemma_finish_many_regex<'a>(work: Seq<Work<'a>>, source: &'a RegexExpr, start: usize,
    tests: Seq<TestView>, regexes: Seq<RegexView>, children: Seq<RegexView>, head: HeadView,
    tail: RegexView)
    requires start == regexes.len(), source@ == RegexView::Concat(children)
        || source@ == RegexView::Union(children) || source@ == RegexView::Intersect(children),
    ensures run_work(work.push(Work::FinishRegex(source, start)), tests, regexes + children)
        == run_work(work, tests, regexes.push(source@)),
        work_scoped(work, head) && dsl::regex_scoped(source@, head) ==>
            work_scoped(work.push(Work::FinishRegex(source, start)), head)
            && (forall|i: int| 0 <= i < children.len() ==> dsl::regex_scoped(#[trigger] children[i], head)),
        work_within(work, tail) && regex_constants_within(source@, tail) ==>
            work_within(work.push(Work::FinishRegex(source, start)), tail)
            && (forall|i: int| 0 <= i < children.len() ==> regex_constants_within(#[trigger] children[i], tail)),
{
    hide(dsl::regex_scoped);
    if work_scoped(work, head) && dsl::regex_scoped(source@, head) {
        assert(forall|i: int| 0 <= i < children.len() ==> dsl::regex_scoped(#[trigger] children[i], head)) by {
            reveal_with_fuel(dsl::regex_scoped, 1);
        }
        lemma_work_scoped_push(work, Work::FinishRegex(source, start), head);
    }
    if work_within(work, tail) && regex_constants_within(source@, tail) {
        lemma_regex_children_within(children, source@, tail);
        lemma_work_within_push(work, Work::FinishRegex(source, start), tail);
    }
    let operands = regexes + children;
    assert(operands.subrange(start as int, operands.len() as int) =~= children);
    assert(operands.take(start as int) =~= regexes);
    assert(work.push(Work::FinishRegex(source, start)).drop_last() =~= work);
    reveal_with_fuel(run_work, 2);
}

pub open spec fn test_cost(test: TestView) -> nat
    decreases test,
{
    match test {
        TestView::And(children) | TestView::Or(children) => 2 + test_forest_cost(children),
        TestView::Atom { comparison: history_syntax::Comparison::Neq, .. } => 3,
        _ => 1,
    }
}
pub open spec fn test_forest_cost(tests: Seq<TestView>) -> nat
    decreases tests,
{
    if tests.len() == 0 { 0 } else { test_forest_cost(tests.drop_last()) + test_cost(tests.last()) }
}
pub open spec fn regex_cost(regex: RegexView) -> nat
    decreases regex,
{
    match regex {
        RegexView::Test(test) => 2 + test_cost(test),
        RegexView::Star(child) | RegexView::Not(child) => 2 + regex_cost(*child),
        RegexView::Concat(children) | RegexView::Union(children) | RegexView::Intersect(children) => 2 + regex_forest_cost(children),
        _ => 1,
    }
}
pub open spec fn regex_forest_cost(regexes: Seq<RegexView>) -> nat
    decreases regexes,
{
    if regexes.len() == 0 { 0 } else { regex_forest_cost(regexes.drop_last()) + regex_cost(regexes.last()) }
}
pub(crate) open spec fn work_cost(work: Seq<Work<'_>>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { work_cost(work.drop_last()) + match work.last() {
        Work::Regex(source) => regex_cost(source@),
        Work::Test(source) => test_cost(source@),
        _ => 1,
    } }
}

pub(crate) proof fn lemma_work_cost_push<'a>(work: Seq<Work<'a>>, task: Work<'a>)
    ensures work_cost(work.push(task)) == work_cost(work) + match task {
        Work::Regex(source) => regex_cost(source@),
        Work::Test(source) => test_cost(source@),
        _ => 1,
    },
{
    assert(work.push(task).drop_last() =~= work);
    assert(work.push(task).last() == task);
    reveal_with_fuel(work_cost, 1);
}


pub proof fn lemma_test_forest_cost_append(left: Seq<TestView>, right: Seq<TestView>)
    ensures test_forest_cost(left + right) == test_forest_cost(left) + test_forest_cost(right),
    decreases right.len(),
{
    if right.len() > 0 {
        lemma_test_forest_cost_append(left, right.drop_last());
        assert((left + right).drop_last() =~= left + right.drop_last());
    } else { assert(left + right =~= left); }
}

pub proof fn lemma_regex_forest_cost_append(left: Seq<RegexView>, right: Seq<RegexView>)
    ensures regex_forest_cost(left + right) == regex_forest_cost(left) + regex_forest_cost(right),
    decreases right.len(),
{
    if right.len() > 0 {
        lemma_regex_forest_cost_append(left, right.drop_last());
        assert((left + right).drop_last() =~= left + right.drop_last());
    } else { assert(left + right =~= left); }
}

pub proof fn lemma_test_extension(tests: Seq<FlatTest<Value>>, more: Seq<FlatTest<Value>>,
    id: nat, source: TestView, head: HeadView, before: RegistryView, fields: RegistryView)
    requires registry_extends(before, fields), more.len() >= tests.len(), more.take(tests.len() as int) == tests,
        test_represents(tests, id, source, head, before),
    ensures test_represents(more, id, source, head, fields),
    decreases source,
{
    reveal_with_fuel(test_represents, 2);
    assert(more[id as int] == tests[id as int]);
    match source {
        TestView::Atom { comparison: history_syntax::Comparison::Neq, .. } => {
            if let FlatTest::And(ids) = tests[id as int] {
                assert(more[ids@[0] as int] == tests[ids@[0] as int]);
                assert(more[ids@[1] as int] == tests[ids@[1] as int]);
            }
        },
        TestView::And(children) | TestView::Or(children) => {
            let ids = test_operands(tests[id as int]);
            assert(ids.len() == children.len());
            assert(flat::references_before(ids, id));
            assert forall|i: int| 0 <= i < children.len() implies
                test_represents(tests, ids[i] as nat, children[i], head, before) by {}
            assert forall|i: int| 0 <= i < children.len() implies
                test_represents(more, ids[i] as nat, children[i], head, fields) by {
                lemma_test_extension(tests, more, ids[i] as nat, children[i], head, before, fields);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_regex_extension(tests: Seq<FlatTest<Value>>, more_tests: Seq<FlatTest<Value>>,
    regexes: Seq<FlatRegex>, more_regexes: Seq<FlatRegex>, id: nat, source: RegexView, head: HeadView, before: RegistryView, fields: RegistryView)
    requires registry_extends(before, fields), more_tests.len() >= tests.len(), more_tests.take(tests.len() as int) == tests,
        more_regexes.len() >= regexes.len(), more_regexes.take(regexes.len() as int) == regexes,
        regex_represents(tests, regexes, id, source, head, before),
    ensures regex_represents(more_tests, more_regexes, id, source, head, fields),
    decreases source,
{
    reveal_with_fuel(regex_represents, 2);
    assert(more_regexes[id as int] == regexes[id as int]);
    match source {
        RegexView::Test(test) => match regexes[id as int] {
            FlatRegex::Test(test_id) => lemma_test_extension(tests, more_tests, test_id as nat, test, head, before, fields),
            _ => {},
        },
        RegexView::Concat(children) | RegexView::Union(children) | RegexView::Intersect(children) => {
            let ids = regex_operands(regexes[id as int]);
            assert forall|i: int| 0 <= i < children.len() implies
                regex_represents(more_tests, more_regexes, ids[i] as nat, children[i], head, fields) by {
                lemma_regex_extension(tests, more_tests, regexes, more_regexes, ids[i] as nat, children[i], head, before, fields);
            }
        },
        RegexView::Star(child) | RegexView::Not(child) => match regexes[id as int] {
            FlatRegex::Star(child_id) | FlatRegex::Complement(child_id) =>
                lemma_regex_extension(tests, more_tests, regexes, more_regexes, child_id as nat, *child, head, before, fields),
            _ => {},
        },
        _ => {},
    }
}

pub proof fn lemma_stack_extension(tests: Seq<FlatTest<Value>>, more_tests: Seq<FlatTest<Value>>,
    regexes: Seq<FlatRegex>, more_regexes: Seq<FlatRegex>, test_ids: Seq<u32>, regex_ids: Seq<u32>,
    test_sources: Seq<TestView>, regex_sources: Seq<RegexView>, head: HeadView, before: RegistryView, fields: RegistryView)
    requires registry_extends(before, fields), more_tests.len() >= tests.len(), more_tests.take(tests.len() as int) == tests,
        more_regexes.len() >= regexes.len(), more_regexes.take(regexes.len() as int) == regexes,
        result_stacks(tests, regexes, test_ids, regex_ids, test_sources, regex_sources, head, before),
    ensures result_stacks(more_tests, more_regexes, test_ids, regex_ids, test_sources, regex_sources, head, fields),
{
    assert forall|i: int| 0 <= i < test_ids.len() implies
        test_represents(more_tests, test_ids[i] as nat, test_sources[i], head, fields) by {
        lemma_test_extension(tests, more_tests, test_ids[i] as nat, test_sources[i], head, before, fields);
    }
    assert forall|i: int| 0 <= i < regex_ids.len() implies
        regex_represents(more_tests, more_regexes, regex_ids[i] as nat, regex_sources[i], head, fields) by {
        lemma_regex_extension(tests, more_tests, regexes, more_regexes, regex_ids[i] as nat, regex_sources[i], head, before, fields);
    }
}


/// All changes are caused by fields/constant occurrences of this rule, including on failure.
pub open spec fn registry_from(old: RegistryView, fields: RegistryView, rule: RuleView) -> bool {
    &&& registry_extends(old, fields)
    &&& registry_names(fields).subset_of(registry_names(old) + dsl::rule_fields(rule))
    &&& forall|f: FieldView| #[trigger] registry_ty(fields).contains_key(f) && !registry_ty(old).contains_key(f) ==>
        exists|v: ValueView| dsl::rule_occurrences(rule).contains((f, PatternView::Constant(v)))
            && value_ty(v) == registry_ty(fields)[f]
}

pub open spec fn occurrence_has_type(rule: RuleView, field: FieldView, ty: Ty) -> bool {
    exists|v: ValueView| dsl::rule_occurrences(rule).contains((field, PatternView::Constant(v))) && value_ty(v) == ty
}

/// The reported field and both type tags come from the input or the registry at entry.
pub open spec fn compile_error(e: CompileError, rule: RuleView, before: RegistryView, cap: nat) -> bool {
    match e {
        CompileError::Runtime(e) => dsl::resource_error(e),
        CompileError::FieldType { field, expected, found } => expected != found && occurrence_has_type(rule, field@, found)
            && ((registry_ty(before).contains_key(field@) && registry_ty(before)[field@] == expected)
                || occurrence_has_type(rule, field@, expected))
            && (!dsl::rule_consistently_typed(rule) || !compatible(registry_ty(before), dsl::rule_ty(rule))),
        CompileError::FieldCapacity { field, capacity } => capacity == cap && dsl::rule_fields(rule).contains(field@)
            && !registry_names(before).contains(field@) && (registry_names(before) + dsl::rule_fields(rule)).len() > cap,
        CompileError::DuplicateHeadField { field } => exists|i: int, j: int| 0 <= i < j < rule.head.len() && (#[trigger] rule.head[i]).0 == field@ && (#[trigger] rule.head[j]).0 == field@,
        CompileError::VariableFieldConflict { name } => exists|i: int, j: int| 0 <= i < j < rule.head.len() && (#[trigger] rule.head[i]).1 == PatternView::Variable(name@) && (#[trigger] rule.head[j]).1 == PatternView::Variable(name@),
        CompileError::UnboundVariable { .. } => !dsl::regex_scoped(rule.tail, rule.head),
    }
}

/// A successful bind changes just its own coordinate; constants leave the scope alone.
pub(crate) proof fn lemma_install_head_scope(
    before: VariableScope<'_>, after: VariableScope<'_>, flat: Seq<FlatHead<Value>>,
    prefix: HeadView, row: (FieldView, PatternView), c: Component, fields: RegistryView,
)
    requires head_represents(flat, prefix, fields), field_at_coord(fields, c, row.0),
        scope_matches(before, prefix, fields), dsl::head_scoped(prefix),
        after.wf(), before.arity_spec() == flat.len(), after.arity_spec() == flat.len(),
        forall|k: int| 0 <= k < prefix.len() ==> (#[trigger] prefix[k]).0 != row.0,
        forall|p: Component| p != c ==> #[trigger] after.name_spec(p) == before.name_spec(p),
        match row.1 {
            PatternView::Variable(x) => after.has_name(c, x) && !before.conflicts(c, x),
            PatternView::Constant(_) => after.name_spec(c) == before.name_spec(c),
        },
    ensures dsl::head_scoped(prefix.push(row)), scope_matches(after, prefix.push(row), fields),
{
    let next = prefix.push(row);
    assert forall|k: int, j: int| 0 <= k < j < next.len() implies
        (#[trigger] next[k]).0 != (#[trigger] next[j]).0 && dsl::distinct_names(next[k].1, next[j].1) by {
        if j < prefix.len() { assert(prefix[k] == next[k]); assert(prefix[j] == next[j]); }
        else if let (PatternView::Variable(x), PatternView::Variable(y)) = (next[k].1, row.1) {
            let m = choose|m: int| slot_for(flat, fields, m, prefix[k]);
            assert(prefix.contains((fields[m].0, PatternView::Variable(x))));
            assert(before.has_name(Component(m as u8), x));
            assert(m != c.0);
        }
    }
    assert forall|m: int, x: FieldView| 0 <= m < after.arity_spec() implies
        (#[trigger] after.has_name(Component(m as u8), x) <==>
            m < fields.len() && next.contains((fields[m].0, PatternView::Variable(x)))) by {
        let p = Component(m as u8);
        if m < fields.len() {
            vstd::seq_lib::lemma_seq_contains_after_push(prefix, row, (fields[m].0, PatternView::Variable(x)));
        }
        assert(before.has_name(p, x) <==> m < fields.len() && prefix.contains((fields[m].0, PatternView::Variable(x))));
        if m != c.0 {
            assert(p != c);
            assert(after.name_spec(p) == before.name_spec(p));
            if m < fields.len() { assert(fields[m].0 != row.0); }
        } else {
            assert(p == c);
            let wanted = (row.0, PatternView::Variable(x));
            if prefix.contains(wanted) {
                let k = prefix.index_of(wanted);
                assert(prefix[k].0 == row.0);
            }
            match row.1 {
                PatternView::Constant(_) => assert(after.has_name(c, x) == before.has_name(c, x)),
                PatternView::Variable(y) => {
                    assert(after.has_name(c, y));
                    assert(after.has_name(c, x) == (x == y));
                },
            }
        }
    }
}

pub(crate) proof fn lemma_install_head_slot(
    old: Seq<FlatHead<Value>>, flat: Seq<FlatHead<Value>>, prefix: HeadView,
    row: (FieldView, PatternView), i: int, fields: RegistryView,
)
    requires head_represents(old, prefix, fields), 0 <= i < old.len(), old[i] is Any,
        flat == old.update(i, flat[i]), slot_for(flat, fields, i, row), row_installed(row, fields),
    ensures head_represents(flat, prefix.push(row), fields),
{
    let next = prefix.push(row);
    assert forall|r| #[trigger] next.contains(r) implies row_installed(r, fields) by {
        if r != row { assert(prefix.contains(r)); }
    }
    assert forall|k: int| #![trigger next[k]] 0 <= k < next.len() implies row_has_slot(flat, fields, next[k]) by {
        if k < prefix.len() {
            let m = choose|m: int| slot_for(old, fields, m, prefix[k]);
            assert(m != i);
            assert(slot_for(flat, fields, m, next[k]));
        } else { assert(slot_for(flat, fields, i, next[k])); }
    }
    assert forall|m: int| 0 <= m < flat.len() && !(#[trigger] flat[m] is Any) implies
        exists|k: int| 0 <= k < next.len() && slot_for(flat, fields, m, next[k]) by {
        if m == i { assert(slot_for(flat, fields, m, next[prefix.len() as int])); }
        else {
            let k = choose|k: int| 0 <= k < prefix.len() && slot_for(old, fields, m, prefix[k]);
            assert(slot_for(flat, fields, m, next[k]));
        }
    }
}

pub proof fn lemma_head_extension(flat: Seq<FlatHead<Value>>, head: HeadView, a: RegistryView, b: RegistryView)
    requires head_represents(flat, head, a), registry_extends(a, b), registry_wf(b, flat.len()),
    ensures head_represents(flat, head, b),
{
    assert forall|j: int| #![trigger head[j]] 0 <= j < head.len() implies row_has_slot(flat, b, head[j]) by {
        let i = choose|i: int| slot_for(flat, a, i, head[j]);
        assert(slot_for(flat, b, i, head[j]));
    }
    assert forall|i: int| 0 <= i < flat.len() && !(#[trigger] flat[i] is Any) implies
        exists|j: int| 0 <= j < head.len() && slot_for(flat, b, i, head[j]) by {
        let j = choose|j: int| 0 <= j < head.len() && slot_for(flat, a, i, head[j]);
        assert(slot_for(flat, b, i, head[j]));
    }
    crate::compile::lemma_registry_monotone(a, b, flat.len());
    assert forall|row| #[trigger] head.contains(row) implies row_installed(row, b) by { assert(row_installed(row, a)); }
    assert(installed(head, b));
    assert(head_covered(flat, head, b));
    assert(no_extra_slots(flat, head, b));
}

pub proof fn lemma_scope_extension(scope: VariableScope<'_>, flat: Seq<FlatHead<Value>>, head: HeadView, a: RegistryView, b: RegistryView)
    requires scope_matches(scope, head, a), head_represents(flat, head, a), registry_extends(a, b), registry_wf(b, flat.len()),
    ensures scope_matches(scope, head, b),
{
    assert forall|i: int, x: FieldView| 0 <= i < scope.arity_spec() implies
        (#[trigger] scope.has_name(Component(i as u8), x) <==> i < b.len() && head.contains((b[i].0, PatternView::Variable(x)))) by {
        if a.len() <= i < b.len() && head.contains((b[i].0, PatternView::Variable(x))) {
            let j = head.index_of((b[i].0, PatternView::Variable(x)));
            let k = choose|k: int| slot_for(flat, a, k, head[j]);
            assert(b[k].0 == b[i].0);
        }
    }
}

pub proof fn lemma_flattened_extension(rule: Rule, flat: FlatRule<Value>, before: RegistryView, after: RegistryView)
    requires flattened(rule, flat, before), registry_extends(before, after), registry_wf(after, flat.source.head@.len()),
    ensures flattened(rule, flat, after),
{
    let p = flat.source;
    lemma_head_extension(p.head@, rule.head@, before, after);
    assert(p.tests@.take(p.tests@.len() as int) =~= p.tests@);
    assert(p.regexes@.take(p.regexes@.len() as int) =~= p.regexes@);
    lemma_regex_extension(p.tests@, p.tests@, p.regexes@, p.regexes@, p.root as nat, rule.tail@, rule.head@, before, after);
    assert forall|i: int| 0 <= i < p.tests@.len() implies flat_test_within(#[trigger] p.tests@[i], rule.tail@, after) by {
        assert(flat_test_within(p.tests@[i], rule.tail@, before));
    }
}

pub proof fn lemma_capacity_failure(rule: RuleView, before: RegistryView, fields: RegistryView, cap: nat, f: FieldView)
    requires registry_wf(fields, cap), fields.len() == cap, registry_from(before, fields, rule),
        !registry_names(fields).contains(f), dsl::rule_fields(rule).contains(f),
    ensures (registry_names(before) + dsl::rule_fields(rule)).len() > cap,
{
    broadcast use vstd::set::group_set_lemmas;
    let names = fields.map_values(|p: (FieldView, Option<Ty>)| p.0);
    assert forall|i: int, j: int| 0 <= i < j < fields.len() implies names[i] != names[j] by { assert(fields[i].0 != fields[j].0); }
    names.unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(registry_names(fields).insert(f), registry_names(before) + dsl::rule_fields(rule));
}

pub proof fn lemma_type_failure(rule: RuleView, before: RegistryView, fields: RegistryView, cap: nat, f: FieldView, v: ValueView)
    requires registry_from(before, fields, rule), registry_wf(before, cap), registry_wf(fields, cap),
        dsl::rule_occurrences(rule).contains((f, PatternView::Constant(v))),
        registry_ty(fields).contains_key(f), registry_ty(fields)[f] != value_ty(v),
    ensures !dsl::rule_consistently_typed(rule) || !compatible(registry_ty(before), dsl::rule_ty(rule)),
        occurrence_has_type(rule, f, value_ty(v)),
        registry_ty(before).contains_key(f) && registry_ty(before)[f] == registry_ty(fields)[f]
            || occurrence_has_type(rule, f, registry_ty(fields)[f]),
{
    crate::compile::lemma_registry_monotone(before, fields, cap);
    if dsl::rule_consistently_typed(rule) {
        let rows = dsl::rule_occurrences(rule);
        crate::verify::dsl::lemma_occurrence_type(rule, rows.index_of((f, PatternView::Constant(v))));
        if !registry_ty(before).contains_key(f) {
            let w = choose|w: ValueView| rows.contains((f, PatternView::Constant(w))) && value_ty(w) == registry_ty(fields)[f];
            crate::verify::dsl::lemma_occurrence_type(rule, rows.index_of((f, PatternView::Constant(w))));
        }
    }
}

pub proof fn lemma_test_installed(tests: Seq<FlatTest<Value>>, id: nat, source: TestView, head: HeadView, fields: RegistryView, cap: nat)
    requires test_represents(tests, id, source, head, fields), registry_wf(fields, cap),
    ensures installed(dsl::test_occurrences(source), fields), decreases source,
{
    reveal_with_fuel(test_represents, 2);
    reveal_with_fuel(dsl::test_occurrences, 2);
    match source {
        TestView::Atom { comparison, pattern } => {
            lemma_test_operands(tests[id as int]);
            let node = if comparison is Eq { tests[id as int] } else { tests[test_operands(tests[id as int])[0] as int] };
            lemma_test_operands(tests[id as int]);
            assert(node is Atom);
            if let FlatTest::Atom { field, term, .. } = node {
                assert(atom_term_represents(field, term, pattern, head, fields));
                crate::compile::lemma_registry_at(fields, cap, field.0 as int);
                crate::compile::lemma_registry_named(fields, pattern.field);
                assert(row_installed((pattern.field, pattern.pattern), fields));
            }
        },
        TestView::And(xs) | TestView::Or(xs) => {
            crate::verify::dsl::lemma_test_occurrences(source);
            let parts = xs.map_values(|t: TestView|dsl::test_occurrences(t));
            assert(dsl::test_occurrences(source) =~= parts.flatten());
            let ids = test_operands(tests[id as int]);
            assert forall|row: (FieldView, PatternView)| #[trigger] parts.flatten().contains(row) implies row_installed(row, fields) by {
                crate::verify::dsl::lemma_flatten_contains(parts, row);
                let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(row);
                lemma_test_installed(tests, ids[i] as nat, xs[i], head, fields, cap);
                assert(parts[i] == dsl::test_occurrences(xs[i]));
                assert(dsl::test_occurrences(xs[i]).contains(row));
            }
        },
        _ => {},
    }
}

pub proof fn lemma_regex_installed(tests: Seq<FlatTest<Value>>, regexes: Seq<FlatRegex>, id: nat, source: RegexView, head: HeadView, fields: RegistryView, cap: nat)
    requires regex_represents(tests, regexes, id, source, head, fields), registry_wf(fields, cap),
    ensures installed(dsl::regex_occurrences(source), fields), decreases source,
{
    reveal_with_fuel(regex_represents, 2);
    reveal_with_fuel(dsl::regex_occurrences, 2);
    match source {
        RegexView::Test(t) => if let FlatRegex::Test(k) = regexes[id as int] { lemma_test_installed(tests, k as nat, t, head, fields, cap); },
        RegexView::Star(r) | RegexView::Not(r) => match regexes[id as int] {
            FlatRegex::Star(k) | FlatRegex::Complement(k) => lemma_regex_installed(tests, regexes, k as nat, *r, head, fields, cap), _ => {},
        },
        RegexView::Concat(xs) | RegexView::Union(xs) | RegexView::Intersect(xs) => {
            crate::verify::dsl::lemma_regex_occurrences(source);
            let parts = xs.map_values(|t: RegexView|dsl::regex_occurrences(t));
            assert(dsl::regex_occurrences(source) =~= parts.flatten());
            let ids = regex_operands(regexes[id as int]);
            assert forall|row: (FieldView, PatternView)| #[trigger] parts.flatten().contains(row) implies row_installed(row, fields) by {
                crate::verify::dsl::lemma_flatten_contains(parts, row);
                let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(row);
                lemma_regex_installed(tests, regexes, ids[i] as nat, xs[i], head, fields, cap);
                assert(parts[i] == dsl::regex_occurrences(xs[i]));
                assert(dsl::regex_occurrences(xs[i]).contains(row));
            }
        },
        _ => {},
    }
}

pub proof fn lemma_flattened_rule_types(rule: Rule, flat: FlatRule<Value>, fields: RegistryView)
    requires flattened(rule, flat, fields),
    ensures dsl::rule_wf(rule@), ty_le(dsl::rule_ty(rule@), registry_ty(fields)),
{
    let p = flat.source;
    lemma_regex_installed(p.tests@, p.regexes@, p.root as nat, rule.tail@, rule.head@, fields, p.head@.len());
    let rows = dsl::rule_occurrences(rule@);
    let names = fields.map_values(|p: (FieldView, Option<Ty>)|p.0);
    names.to_set_ensures();
    assert forall|i: int| 0 <= i < rows.len() implies registry_names(fields).contains((#[trigger] rows[i]).0)
        && match rows[i].1 { PatternView::Constant(v) => registry_ty(fields).contains_key(rows[i].0) && registry_ty(fields)[rows[i].0] == value_ty(v), _ => true } by {
        if i < rule.head@.len() { assert(rule.head@.contains(rows[i])); }
        else { assert(dsl::regex_occurrences(rule.tail@)[i - rule.head@.len()] == rows[i]); assert(dsl::regex_occurrences(rule.tail@).contains(rows[i])); }
        assert(row_installed(rows[i], fields));
    }
    crate::verify::dsl::lemma_rule_types(rule@, registry_ty(fields));
    crate::verify::dsl::lemma_rule_field_bound(rule@, names);
}

/// Every event in a partition retains the original word's coordinate count.
pub proof fn lemma_partition_arity<C>(parts: Seq<Seq<Seq<C>>>, arity: nat)
    requires forall|i: int| 0 <= i < parts.flatten().len() ==> parts.flatten()[i].len() == arity,
    ensures forall|i: int, j: int| 0 <= i < parts.len() && 0 <= j < parts[i].len()
        ==> parts[i][j].len() == arity,
    decreases parts.len(),
{
    if parts.len() > 0 {
        assert(parts =~= parts.drop_last().push(parts.last()));
        parts.drop_last().lemma_flatten_push(parts.last());
        let prefix = parts.drop_last().flatten();
        assert forall|j: int| 0 <= j < prefix.len() implies prefix[j].len() == arity by {
            assert(prefix[j] == parts.flatten()[j]);
        }
        lemma_partition_arity(parts.drop_last(), arity);
        assert forall|i: int, j: int| 0 <= i < parts.len() && 0 <= j < parts[i].len()
            implies parts[i][j].len() == arity by {
            if i < parts.len() - 1 { assert(parts[i] == parts.drop_last()[i]); }
            else {
                assert(parts[i] == parts.last());
                assert(parts[i][j] == parts.flatten()[prefix.len() as int + j]);
            }
        }
    }
}

/// A field - local name in the head is lowered to a bind and its own coordinate in the tail.
pub fn named_variable_client<R: FieldResolver, L: Limits>(head: Head, field: alloc::string::String, name: alloc::string::String,
    resolver: &mut R, limits: &mut L, world: &mut ObservationWorld) -> (result: Result<FlatRule<Value>, CompileError>)
    requires registry_wf(old(resolver).fields(), old(resolver).capacity_spec()), dsl::head_scoped(head@),
        dsl::head_pattern(head@, field@) == Some(PatternView::Variable(name@)),
    ensures crate::verify::history_specs::no_invariant_compile_failure(result),
        !(result matches Err(CompileError::VariableFieldConflict{..})), !(result matches Err(CompileError::UnboundVariable{..})),
        result matches Ok(flat) ==> flat.mode == RuleMode::Require && match flat.source.regexes@[flat.source.root as int] {
            FlatRegex::Test(id) => match flat.source.tests@[id as int] {
                FlatTest::Atom { field: c, term: FlatTerm::Variable(v), positive } => positive && c == v && field_at_coord(final(resolver).fields(), c, field@)
                    && flat.source.head@[c.0 as int] is Bind, _ => false }, _ => false },
{
    let source = Rule::new(RuleMode::Require, head, RegexExpr::test(TestExpr::atom(history_syntax::Comparison::Eq,
        history_syntax::AtomPattern { field, pattern: Pattern::Variable(name) })));
    let result = crate::flatten::flatten_rule(&source, resolver, limits, world);
    proof {
        reveal_with_fuel(history_syntax::spec::records::regex_view, 2); reveal_with_fuel(history_syntax::spec::records::test_view, 2);
        reveal_with_fuel(regex_represents, 2); reveal_with_fuel(test_represents, 2);
        crate::verify::dsl::lemma_head_pattern_lookup(head@, field@);
        if let Ok(flat) = &result {
            let j = head@.index_of((field@, PatternView::Variable(name@)));
            let i = choose|i: int| slot_for(flat.source.head@, resolver.fields(), i, head@[j]);
            assert(flat.source.head@[i] is Bind);
        }
    }
    source.dispose(); result
}

pub fn constant_head_client<R: FieldResolver, L: Limits>(head: Head, resolver: &mut R, limits: &mut L, world: &mut ObservationWorld)
    -> (result: Result<FlatRule<Value>, CompileError>)
    requires registry_wf(old(resolver).fields(), old(resolver).capacity_spec()),
        forall|i: int| 0 <= i < head@.len() ==> (#[trigger] head@[i]).1 is Constant,
    ensures crate::verify::history_specs::no_invariant_compile_failure(result),
        !(result matches Err(CompileError::VariableFieldConflict{..})), !(result matches Err(CompileError::UnboundVariable{..})),
        !(result matches Err(CompileError::Runtime(crate::errors::HistoryError::InvalidPolicy{..}))),
{
    let source = Rule::new(RuleMode::Require, head, RegexExpr::all());
    let result = crate::flatten::flatten_rule(&source, resolver, limits, world);
    source.dispose(); result
}
}

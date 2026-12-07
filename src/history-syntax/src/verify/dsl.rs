//! Termination of iterative rule disposal and a client of the source constructors.

use crate::spec::records::{RegexView, convert_fields, fields_sorted, regex_view, stable_fields};
use crate::syntax::{Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr};
use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};


/// Remaining source nodes, used to prove that iterative disposal terminates.
pub open spec fn test_nodes(test: TestExpr) -> nat
    decreases test,
{
    1 + match test {
        TestExpr::And(children) | TestExpr::Or(children) => test_forest_nodes(children@),
        _ => 0,
    }
}

pub open spec fn test_forest_nodes(tests: Seq<TestExpr>) -> nat
    decreases tests,
{
    if tests.len() == 0 { 0 }
    else { test_forest_nodes(tests.drop_last()) + test_nodes(tests.last()) }
}

pub open spec fn regex_nodes(regex: RegexExpr) -> nat
    decreases regex,
{
    1 + match regex {
        RegexExpr::Union(children) | RegexExpr::Concat(children) | RegexExpr::Intersect(children) =>
            regex_forest_nodes(children@),
        RegexExpr::Star(child) | RegexExpr::Not(child) => regex_nodes(*child),
        _ => 0,
    }
}

pub open spec fn regex_forest_nodes(regexes: Seq<RegexExpr>) -> nat
    decreases regexes,
{
    if regexes.len() == 0 { 0 }
    else { regex_forest_nodes(regexes.drop_last()) + regex_nodes(regexes.last()) }
}

pub proof fn lemma_test_forest_append(left: Seq<TestExpr>, right: Seq<TestExpr>)
    ensures test_forest_nodes(left + right) == test_forest_nodes(left) + test_forest_nodes(right),
    decreases right.len(),
{
    if right.len() > 0 {
        lemma_test_forest_append(left, right.drop_last());
        assert((left + right).drop_last() =~= left + right.drop_last());
        assert((left + right).last() == right.last());
    } else {
        assert(left + right =~= left);
    }
}

pub proof fn lemma_regex_forest_append(left: Seq<RegexExpr>, right: Seq<RegexExpr>)
    ensures regex_forest_nodes(left + right) == regex_forest_nodes(left) + regex_forest_nodes(right),
    decreases right.len(),
{
    if right.len() > 0 {
        lemma_regex_forest_append(left, right.drop_last());
        assert((left + right).drop_last() =~= left + right.drop_last());
        assert((left + right).last() == right.last());
    } else {
        assert(left + right =~= left);
    }
}

/// Rule construction preserves its named patterns and its tail.
pub fn constructor_client(fields: Vec<(String, Pattern)>) -> (rule: Rule)
    ensures
        rule@.mode == RuleMode::Require,
        fields_sorted(rule.head.0@),
        stable_fields(convert_fields(fields@), rule.head.0@),
        rule@.tail == RegexView::Not(Box::new(RegexView::Epsilon)),
{
    proof! {
        reveal_with_fuel(regex_view, 2);
        crate::verify::records::lemma_vec_field_input(fields);
    }
    let head = Head::new(fields);
    let tail = RegexExpr::complement(RegexExpr::epsilon());
    Rule::new(RuleMode::Require, head, tail)
}
}

//! Logical views of rules over named record fields.

use crate::spec::records::{FieldView, ValueView};
use crate::syntax::{AtomPattern, Comparison, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr};
use alloc::boxed::Box;
use alloc::string::String;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

pub enum PatternView {
    Constant(ValueView),
    Variable(Seq<char>),
}

pub type HeadView = Seq<(FieldView, PatternView)>;

pub struct AtomView {
    pub field: FieldView,
    pub pattern: PatternView,
}

pub enum TestView {
    True,
    False,
    Atom { comparison: Comparison, pattern: AtomView },
    And(Seq<TestView>),
    Or(Seq<TestView>),
}

pub enum RegexView {
    Empty, All, Epsilon,
    Test(TestView),
    Union(Seq<RegexView>),
    Concat(Seq<RegexView>),
    Star(Box<RegexView>),
    Intersect(Seq<RegexView>),
    Not(Box<RegexView>),
}

pub struct RuleView {
    pub mode: RuleMode,
    pub head: HeadView,
    pub tail: RegexView,
}

impl View for Pattern {
    type V = PatternView;
    open spec fn view(&self) -> Self::V {
        match self {
            Pattern::Constant(value) => PatternView::Constant(value@),
            Pattern::Variable(name) => PatternView::Variable(name@),
        }
    }
}

impl View for Head {
    type V = HeadView;
    open spec fn view(&self) -> Self::V {
        self.0@.map(|_i: int, entry: (String, Pattern)| (entry.0@, entry.1@))
    }
}

impl View for AtomPattern {
    type V = AtomView;
    open spec fn view(&self) -> Self::V {
        AtomView { field: self.field@, pattern: self.pattern@ }
    }
}

pub open spec fn test_view(test: TestExpr) -> TestView
    decreases test,
{
    match test {
        TestExpr::True => TestView::True,
        TestExpr::False => TestView::False,
        TestExpr::Atom { comparison, pattern } => TestView::Atom { comparison, pattern: pattern@ },
        TestExpr::And(children) => TestView::And(Seq::new(children@.len(), |i: int|
            if 0 <= i < children@.len() { test_view(children@[i]) } else { TestView::False })),
        TestExpr::Or(children) => TestView::Or(Seq::new(children@.len(), |i: int|
            if 0 <= i < children@.len() { test_view(children@[i]) } else { TestView::False })),
    }
}

impl View for TestExpr {
    type V = TestView;
    open spec fn view(&self) -> Self::V { test_view(*self) }
}

pub open spec fn regex_view(regex: RegexExpr) -> RegexView
    decreases regex,
{
    match regex {
        RegexExpr::Empty => RegexView::Empty,
        RegexExpr::All => RegexView::All,
        RegexExpr::Epsilon => RegexView::Epsilon,
        RegexExpr::Test(test) => RegexView::Test(test_view(test)),
        RegexExpr::Union(children) => RegexView::Union(Seq::new(children@.len(), |i: int|
            if 0 <= i < children@.len() { regex_view(children@[i]) } else { RegexView::Empty })),
        RegexExpr::Concat(children) => RegexView::Concat(Seq::new(children@.len(), |i: int|
            if 0 <= i < children@.len() { regex_view(children@[i]) } else { RegexView::Empty })),
        RegexExpr::Star(child) => RegexView::Star(Box::new(regex_view(*child))),
        RegexExpr::Intersect(children) => RegexView::Intersect(Seq::new(children@.len(), |i: int|
            if 0 <= i < children@.len() { regex_view(children@[i]) } else { RegexView::Empty })),
        RegexExpr::Not(child) => RegexView::Not(Box::new(regex_view(*child))),
    }
}

impl View for RegexExpr {
    type V = RegexView;
    open spec fn view(&self) -> Self::V { regex_view(*self) }
}

impl View for Rule {
    type V = RuleView;
    open spec fn view(&self) -> Self::V {
        RuleView { mode: self.mode, head: self.head@, tail: self.tail@ }
    }
}

} // verus!

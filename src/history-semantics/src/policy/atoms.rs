//! One-event comparisons over named record fields.

use alloc::string::String;
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::{AtomView, PatternView, TestView};
use history_syntax::{AtomPattern, Comparison, Pattern, TestExpr, Value};
use vstd::prelude::*;

/// Name of a head variable.
pub type HeadVariable = &'static str;

verus! {
/// Head variable bound to the acting principal.
pub const PRINCIPAL_VAR: HeadVariable = "p";
/// Head variable bound to the candidate's resource.
pub const RESOURCE_VAR: HeadVariable = "r";
}

/// Compares the value at `field` against a constant or a head-bound variable.
#[verus_verify]
#[verus_spec(result => ensures result@ == (TestView::Atom {
    comparison, pattern: AtomView { field: field@, pattern: pattern@ },
}))]
pub fn field_is(field: &str, comparison: Comparison, pattern: Pattern) -> TestExpr {
    TestExpr::atom(
        comparison,
        AtomPattern {
            field: String::from_str(field),
            pattern,
        },
    )
}

/// Compares `principal` with `p` from the candidate.
#[verus_verify]
#[verus_spec(result => ensures result@ == (TestView::Atom {
    comparison, pattern: AtomView { field: "principal"@, pattern: PatternView::Variable(PRINCIPAL_VAR@) },
}))]
pub fn principal_is(comparison: Comparison) -> TestExpr {
    field_is(
        "principal",
        comparison,
        Pattern::Variable(String::from_str(PRINCIPAL_VAR)),
    )
}

/// Compares `resource` with `r` from the candidate.
#[verus_verify]
#[verus_spec(result => ensures result@ == (TestView::Atom {
    comparison, pattern: AtomView { field: "resource"@, pattern: PatternView::Variable(RESOURCE_VAR@) },
}))]
pub fn resource_is(comparison: Comparison) -> TestExpr {
    field_is(
        "resource",
        comparison,
        Pattern::Variable(String::from_str(RESOURCE_VAR)),
    )
}

/// Compares `action` with a constant.
#[verus_verify]
#[verus_spec(result => ensures result@ == (TestView::Atom {
    comparison, pattern: AtomView { field: "action"@, pattern: PatternView::Constant(action@) },
}))]
pub fn action_is(action: Value, comparison: Comparison) -> TestExpr {
    field_is("action", comparison, Pattern::Constant(action))
}

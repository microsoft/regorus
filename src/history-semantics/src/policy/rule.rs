//! The rule/diagnostic pairing a policy table is built from, generalized over the per-policy
//! context a denial renders from.

use alloc::{boxed::Box, string::String, vec, vec::Vec};

#[cfg(verus_keep_ghost)]
use self::verify::{diagnostic_identity, policy_rule_diagnostic, policy_rule_source};
use super::atoms::{PRINCIPAL_VAR, RESOURCE_VAR};
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::PatternView;
use history_syntax::{Head, Pattern, RegexExpr, Rule, RuleMode, Value};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::view::DeepView;

/// Renders a violated rule's `(failed_precondition, allowed_fixes)` from the policy's context.
#[cfg(not(verus_keep_ghost))]
pub type Diagnostic<C> = Box<dyn Fn(&C) -> (String, Vec<String>)>;
#[cfg(verus_keep_ghost)]
pub type Diagnostic<C> = NativeDiagnostic<C>;

/// One trace-policy rule paired with the diagnostic its violation surfaces.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(C))]
pub struct PolicyRule<C> {
    pub rule: Rule,
    pub diagnostic: Diagnostic<C>,
}

type DiagnosticRenderer<C> = dyn Fn(&C) -> (String, Vec<String>);

// Only callback storage is opaque; the raw payload avoids a recursive ghost alias.
#[doc(hidden)]
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(C))]
pub struct NativeDiagnostic<C> {
    pub(crate) inner: Box<DiagnosticRenderer<C>>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<C> NativeDiagnostic<C> {
    // Equality witness only: no freshness or uniqueness is assumed.
    pub uninterp spec fn id(&self) -> int;
}

pub mod verify {
    use super::*;

    pub uninterp spec fn policy_rule_source<C>(item: PolicyRule<C>) -> Rule;
    pub uninterp spec fn policy_rule_diagnostic<C>(item: PolicyRule<C>) -> int;

    // Identity of the supplied native Box only; no freshness or output law.
    pub open spec fn diagnostic_identity<C>(diagnostic: Diagnostic<C>) -> int {
        diagnostic.id()
    }

    pub uninterp spec fn diagnostic_output<C>(id: int, context: C,
        failed: Seq<char>, fixes: Seq<Seq<char>>) -> bool;
}
}

/// Stores the supplied callback in the same single Box used by native diagnostics.
#[doc(hidden)]
#[verus_verify]
#[verus_verify(external_body)]
#[verus_spec(result => requires
    forall|argument: &C| call_requires(diagnostic, (argument,)),
    ensures forall|value: C, output: (String, Vec<String>)|
        verify::diagnostic_output(diagnostic_identity(result), value,
            output.0@, output.1.deep_view()) ==>
            exists|argument: &C| *argument == value
                && call_ensures(diagnostic, (argument,), output))]
pub fn diagnostic_from_fn<C, F: Fn(&C) -> (String, Vec<String>) + 'static>(
    diagnostic: F,
) -> Diagnostic<C> {
    #[cfg(verus_keep_ghost)]
    {
        NativeDiagnostic {
            inner: Box::new(diagnostic),
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        Box::new(diagnostic)
    }
}

// The sole trusted constructor operation is native source/callback field storage.
#[verus_verify]
#[verus_verify(external_body)]
#[verus_spec(result => ensures policy_rule_source(result) == rule,
    policy_rule_diagnostic(result) == diagnostic_identity(diagnostic))]
pub(crate) fn pack_policy_rule<C>(rule: Rule, diagnostic: Diagnostic<C>) -> PolicyRule<C> {
    PolicyRule { rule, diagnostic }
}

/// Forbids the action for a candidate with a principal and a resource when `tail` matches.
#[verus_verify]
#[verus_spec(result => ensures
    policy_rule_source(result).mode == RuleMode::Forbid,
    policy_rule_source(result).head@ == seq![
        ("action"@, PatternView::Constant(action@)),
        ("principal"@, PatternView::Variable(PRINCIPAL_VAR@)),
        ("resource"@, PatternView::Variable(RESOURCE_VAR@)),
    ],
    policy_rule_source(result).tail == tail,
    policy_rule_diagnostic(result) == diagnostic_identity(diagnostic),
)]
pub fn forbid<C>(action: Value, tail: RegexExpr, diagnostic: Diagnostic<C>) -> PolicyRule<C> {
    // Already in canonical field order.
    let head = Head(vec![
        (String::from_str("action"), Pattern::Constant(action)),
        (
            String::from_str("principal"),
            Pattern::Variable(String::from_str(PRINCIPAL_VAR)),
        ),
        (
            String::from_str("resource"),
            Pattern::Variable(String::from_str(RESOURCE_VAR)),
        ),
    ]);
    proof! {
        broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};
        assert(head@ =~= seq![("action"@, PatternView::Constant(action@)),
            ("principal"@, PatternView::Variable(PRINCIPAL_VAR@)),
            ("resource"@, PatternView::Variable(RESOURCE_VAR@))]);
    }
    let rule = Rule::new(RuleMode::Forbid, head, tail);
    pack_policy_rule(rule, diagnostic)
}

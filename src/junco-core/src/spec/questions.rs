//! Policy refinement, coverage, and tail inclusion over named records. A declared domain
//! asserts presence as well as membership. Undeclared fields may be absent.

use crate::spec::semantics::{head_matches, history_view, lang, policy_denies, rule_violated_view};
use alloc::string::String;
use history_syntax::spec::records::*;
use history_syntax::{MAX_ARITY, Record, RuleMode, Ty, Value};
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::map::group_map_lemmas};

pub type DomainsView = Map<FieldView, Option<Set<ValueView>>>;
/// Includes every registered field, even when it has no known present values. Absence
/// is a separate, always-known class (not a `ValueView` and never a fresh choice).
pub type KnownView = Map<FieldView, Set<ValueView>>;

pub open spec fn domain_at(d: DomainsView, k: FieldView) -> Option<Set<ValueView>> {
    if d.contains_key(k) { d[k] } else { None }
}

pub open spec fn in_domain(domain: Option<Set<ValueView>>, value: ValueView) -> bool {
    match domain { None => true, Some(vs) => vs.contains(value) }
}

pub open spec fn all_of_type(vs: Set<ValueView>, t: Ty) -> bool {
    forall|v: ValueView| #[trigger] vs.contains(v) ==> value_ty(v) == t
}

pub open spec fn domains_wf(d: DomainsView) -> bool {
    d.dom().len() <= MAX_ARITY && forall|k: FieldView| #[trigger] d.contains_key(k) ==> match d[k] {
        None => true,
        Some(vs) => vs.len() > 0 && (exists|t: Ty| #[trigger] all_of_type(vs, t)),
    }
}

pub open spec fn event_in(d: DomainsView, e: RecordView) -> bool {
    forall|k: FieldView| #[trigger] domain_at(d, k) is Some ==>
        e.contains_key(k) && in_domain(domain_at(d, k), e[k])
}

pub open spec fn history_in(d: DomainsView, h: Seq<RecordView>) -> bool {
    forall|i: int| 0 <= i < h.len() ==> #[trigger] event_in(d, h[i])
}

pub open spec fn in_domains(d: DomainsView, c: RecordView, h: Seq<RecordView>) -> bool {
    event_in(d, c) && history_in(d, h)
}

pub open spec fn denies_view(p: Seq<RuleView>, c: RecordView, h: Seq<RecordView>) -> bool {
    exists|i: int| 0 <= i < p.len() && #[trigger] rule_violated_view(p[i], c, h)
}

pub proof fn lemma_concrete_denial(p: Seq<RuleView>, c: Record, h: Seq<Record>)
    ensures policy_denies(p, c, h) == denies_view(p, c@, history_view(h)),
{
    if policy_denies(p, c, h) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] crate::spec::semantics::rule_violated(p[i], c, h);
        assert(rule_violated_view(p[i], c@, history_view(h)));
    } else if denies_view(p, c@, history_view(h)) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] rule_violated_view(p[i], c@, history_view(h));
        assert(crate::spec::semantics::rule_violated(p[i], c, h));
    }
}

pub open spec fn refines(d: DomainsView, p: Seq<RuleView>, q: Seq<RuleView>) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && !denies_view(p, c, h)
        ==> !#[trigger] denies_view(q, c, h)
}

pub open spec fn covers(d: DomainsView, p: Seq<RuleView>, rule: RuleView) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && #[trigger] rule_violated_view(rule, c, h)
        ==> denies_view(p, c, h)
}

pub open spec fn never_denies(d: DomainsView, rule: RuleView) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) ==> !#[trigger] rule_violated_view(rule, c, h)
}

pub open spec fn always_denies(d: DomainsView, rule: RuleView) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && head_matches(rule.head, c)
        ==> #[trigger] rule_violated_view(rule, c, h)
}

pub open spec fn forbid_all(head: HeadView) -> RuleView {
    RuleView { mode: RuleMode::Forbid, head, tail: RegexView::All }
}

pub open spec fn tails_included(d: DomainsView, head: HeadView, left: RegexView, right: RegexView) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && head_matches(head, c)
        && #[trigger] lang(left, head, c, h) ==> lang(right, head, c, h)
}

/// Keep concrete names and constant representatives in the symbolic row witness. Logical
/// equality everywhere below is equality of their views, not of Rust representations.
pub enum SymbolicView { Constant(Value), Fresh(nat) }
pub type SymbolicRecordView = Seq<(String, SymbolicView)>;
pub struct CexView { pub candidate: SymbolicRecordView, pub history: Seq<SymbolicRecordView> }
pub enum InclusionView { Holds, Counterexample(CexView), Exhausted }
pub type FreshChoice = spec_fn(FieldView) -> spec_fn(nat) -> Value;

pub open spec fn symbol_at(row: SymbolicRecordView, k: FieldView) -> Option<SymbolicView> {
    let names = field_names(row);
    if names.contains(k) { Some(row[names.index_of(k)].1) } else { None }
}

pub open spec fn value_of(s: SymbolicView, f: spec_fn(nat) -> Value) -> Value {
    match s { SymbolicView::Constant(v) => v, SymbolicView::Fresh(n) => f(n) }
}

/// Concrete, finite input rows for `Record::new`. Choosing a value never creates or removes a field.
pub open spec fn rows_of(row: SymbolicRecordView, f: FreshChoice) -> Seq<(String, Value)> {
    row.map_values(|p: (String, SymbolicView)| (p.0, value_of(p.1, f(p.0@))))
}

pub open spec fn event_of(row: SymbolicRecordView, f: FreshChoice) -> RecordView {
    fields_view(rows_of(row, f))
}

pub open spec fn history_of(cex: CexView, f: FreshChoice) -> Seq<RecordView> {
    cex.history.map_values(|row: SymbolicRecordView| event_of(row, f))
}

pub open spec fn uses(row: SymbolicRecordView, k: FieldView, n: nat) -> bool {
    symbol_at(row, k) == Some(SymbolicView::Fresh(n))
}

pub open spec fn fresh_used(cex: CexView, k: FieldView) -> ISet<nat> {
    ISet::new(|n: nat| uses(cex.candidate, k, n) || exists|i: int| 0 <= i < cex.history.len()
        && #[trigger] uses(cex.history[i], k, n))
}

pub open spec fn symbolic_row_wf(d: DomainsView, known: KnownView, row: SymbolicRecordView) -> bool {
    &&& row.len() <= MAX_ARITY && field_names(row).no_duplicates()
    &&& field_names(row).to_set().subset_of(known.dom())
    &&& forall|k: FieldView| match #[trigger] symbol_at(row, k) {
        Some(SymbolicView::Constant(v)) => known[k].contains(v@) && in_domain(domain_at(d, k), v@),
        Some(SymbolicView::Fresh(_)) | None => domain_at(d, k) is None,
    }
}

pub open spec fn cex_wf(d: DomainsView, known: KnownView, cex: CexView) -> bool {
    &&& known.dom().len() <= MAX_ARITY && domains_wf(d) && d.dom().subset_of(known.dom())
    &&& symbolic_row_wf(d, known, cex.candidate)
    &&& forall|i: int| 0 <= i < cex.history.len() ==> #[trigger] symbolic_row_wf(d, known, cex.history[i])
}

pub open spec fn fresh_value(v: Value, t: Ty, known: Set<ValueView>, domain: Option<Set<ValueView>>) -> bool {
    value_ty(v@) == t && !known.contains(v@) && in_domain(domain, v@)
}

pub open spec fn choice_ok(f: spec_fn(nat) -> Value, used: ISet<nat>, known: Set<ValueView>,
    domain: Option<Set<ValueView>>, t: Ty) -> bool {
    &&& all_of_type(known, t)
    &&& forall|m: nat, n: nat| #![trigger used.contains(m), used.contains(n)]
        used.contains(m) && used.contains(n) && m != n ==> f(m)@ != f(n)@
    &&& forall|n: nat| #[trigger] used.contains(n) ==> fresh_value(f(n), t, known, domain)
}

pub open spec fn field_choice_ok(d: DomainsView, known: KnownView, cex: CexView, k: FieldView,
    f: spec_fn(nat) -> Value) -> bool {
    exists|t: Ty| #[trigger] choice_ok(f, fresh_used(cex, k), known[k], domain_at(d, k), t)
}

pub open spec fn admissible(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice) -> bool {
    cex_wf(d, known, cex) && forall|k: FieldView| known.contains_key(k) ==>
        #[trigger] field_choice_ok(d, known, cex, k, f(k))
}

/// A concrete, bounded input for `materialize_rows`. The public record constructor
/// sorts the live prefix; the rest of the buffer has no semantic meaning.
pub type RowBuffer = [(String, Value); MAX_ARITY];

pub open spec fn realizable(r: RecordView) -> bool {
    exists|buf: RowBuffer, len: usize| len <= MAX_ARITY
        && field_names(buf@.take(len as int)).no_duplicates() && #[trigger] fields_view(buf@.take(len as int)) == r
}

pub open spec fn instantiates(cex: CexView, f: FreshChoice, c: RecordView, h: Seq<RecordView>) -> bool {
    c == event_of(cex.candidate, f) && h == history_of(cex, f)
}

pub open spec fn cex_has_instance(d: DomainsView, known: KnownView, cex: CexView) -> bool {
    exists|f: FreshChoice, c: RecordView, h: Seq<RecordView>| admissible(d, known, cex, f)
        && #[trigger] instantiates(cex, f, c, h) && in_domains(d, c, h)
        && realizable(c) && (forall|i: int| 0 <= i < h.len() ==> #[trigger] realizable(h[i]))
        && lub_exists((h.push(c)).map_values(|r: RecordView| record_ty(r)))
}

pub type Question = spec_fn(RecordView, Seq<RecordView>) -> bool;

pub open spec fn every_instance(d: DomainsView, known: KnownView, cex: CexView, fails: Question) -> bool {
    forall|f: FreshChoice, c: RecordView, h: Seq<RecordView>| admissible(d, known, cex, f)
        && #[trigger] instantiates(cex, f, c, h) ==> in_domains(d, c, h) && fails(c, h)
}

/// Each member is a present, realizable value distinct from every known value. The
/// implicit absent class occupies no slot in this pool, even when there are no constants.
pub open spec fn fresh_pool(vs: Seq<Value>, k: nat, t: Ty, fixed: Set<ValueView>, d: Option<Set<ValueView>>) -> bool {
    &&& vs.len() == k && all_of_type(fixed, t)
    &&& forall|a: int, b: int| 0 <= a < b < vs.len() ==> (#[trigger] vs[a])@ != (#[trigger] vs[b])@
    &&& forall|a: int| 0 <= a < vs.len() ==> fresh_value(#[trigger] vs[a], t, fixed, d)
}

pub open spec fn fresh_capacity(d: DomainsView, known: KnownView, field: FieldView, k: nat) -> bool {
    exists|t: Ty, vs: Seq<Value>| #[trigger] fresh_pool(vs, k, t, known[field], domain_at(d, field))
}

pub open spec fn capacity_for(d: DomainsView, known: KnownView, cex: CexView) -> bool {
    forall|k: FieldView| known.contains_key(k) ==> #[trigger] fresh_capacity(d, known, k, fresh_used(cex, k).len())
}

/// Distinguish absence independently of every present constant, including at a field
/// with no known present values. Unregistered fields are invisible to candidate cases.
pub open spec fn same_profile(known: KnownView, c: RecordView, c2: RecordView) -> bool {
    forall|k: FieldView| #[trigger] known.contains_key(k) ==>
        c.contains_key(k) == c2.contains_key(k) && (c.contains_key(k) ==>
            forall|v: ValueView| #[trigger] known[k].contains(v) ==> (c[k] == v) == (c2[k] == v))
}

pub open spec fn shortest(d: DomainsView, n: nat, fails: Question) -> bool {
    forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && h.len() < n ==> !#[trigger] fails(c, h)
}

pub open spec fn shortest_in_case(d: DomainsView, known: KnownView, c: RecordView, n: nat, fails: Question) -> bool {
    forall|c2: RecordView, h: Seq<RecordView>| in_domains(d, c2, h) && h.len() < n
        && same_profile(known, c, c2) ==> !#[trigger] fails(c2, h)
}

pub open spec fn minimal_in_case(d: DomainsView, known: KnownView, cex: CexView, fails: Question) -> bool {
    forall|f: FreshChoice, c: RecordView, h: Seq<RecordView>| admissible(d, known, cex, f)
        && #[trigger] instantiates(cex, f, c, h) ==> shortest_in_case(d, known, c, cex.history.len(), fails)
}

/// Field-indexed projection of the semantics' head-and-tail constant list.
pub open spec fn constants_at(constants: Seq<(FieldView, ValueView)>, k: FieldView) -> Set<ValueView> {
    constants.filter(|p: (FieldView, ValueView)| p.0 == k).map_values(|p: (FieldView, ValueView)| p.1).to_set()
}

} // verus!

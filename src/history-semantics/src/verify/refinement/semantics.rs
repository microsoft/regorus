//! Policy reduction and invariance under field-local renaming of present values.
use history_syntax::spec::records::*;
use junco_core::spec::questions::{DomainsView, covers, denies_view, in_domains, refines};
use junco_core::spec::semantics::*;
use junco_core::verify::{dsl, encoding as enc};
use vstd::prelude::*;

verus! {
broadcast use vstd::seq::group_seq_lemmas;

/// `P ⊑ Q` iff `P` covers every rule of `Q` (appendix `app:policy-reduction`).
pub open spec fn stmt_refines_iff_covers() -> bool {
    forall|domains: DomainsView, p: Seq<RuleView>, q: Seq<RuleView>|
        #[trigger] refines(domains, p, q) <==> forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i])
}

/// Removing a covered rule changes no decision (appendix `app:policy-reduction`): with `others` the policy
/// without the rule, the two policies deny the same pairs iff `others` covers the rule.
pub open spec fn stmt_redundant_iff_covered() -> bool {
    forall|domains: DomainsView, others: Seq<RuleView>, rule: RuleView|
        #[trigger] covers(domains, others, rule) <==> forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
}

pub proof fn lemma_policy_denies_push(
    policy: Seq<RuleView>, rule: RuleView, c: RecordView, h: Seq<RecordView>,
)
    ensures
        denies_view(policy.push(rule), c, h)
            == (denies_view(policy, c, h) || rule_violated_view(rule, c, h)),
{
    let q = policy.push(rule);
    if denies_view(policy, c, h) {
        let i = choose|i: int| 0 <= i < policy.len() && #[trigger] rule_violated_view(policy[i], c, h);
        assert(q[i] == policy[i]);
        assert(rule_violated_view(q[i], c, h));
    }
    if rule_violated_view(rule, c, h) {
        let n = policy.len() as int;
        assert(q[n] == rule);
        assert(rule_violated_view(q[n], c, h));
    }
    if denies_view(q, c, h) {
        let i = choose|i: int| 0 <= i < q.len() && #[trigger] rule_violated_view(q[i], c, h);
        if i < policy.len() {
            assert(q[i] == policy[i]);
            assert(rule_violated_view(policy[i], c, h));
        }
    }
}

pub proof fn theorem_refines_iff_covers()
    ensures stmt_refines_iff_covers(),
{
    assert forall|domains: DomainsView, p: Seq<RuleView>, q: Seq<RuleView>|
        #[trigger] refines(domains, p, q) <==> forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i])
    by {
        if refines(domains, p, q) {
            assert forall|i: int| 0 <= i < q.len() implies covers(domains, p, #[trigger] q[i]) by {
                assert forall|c: RecordView, h: Seq<RecordView>|
                    in_domains(domains, c, h) && #[trigger] rule_violated_view(q[i], c, h)
                    implies denies_view(p, c, h) by {
                    assert(denies_view(q, c, h));
                    assert(denies_view(q, c, h));
                }
            }
        }
        if forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i]) {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h) && !denies_view(p, c, h)
                implies !#[trigger] denies_view(q, c, h) by {
                if denies_view(q, c, h) {
                    let i = choose|i: int| 0 <= i < q.len() && #[trigger] rule_violated_view(q[i], c, h);
                    assert(covers(domains, p, q[i]));
                }
            }
        }
    }
}

pub proof fn theorem_redundant_iff_covered()
    ensures stmt_redundant_iff_covered(),
{
    assert forall|domains: DomainsView, others: Seq<RuleView>, rule: RuleView|
        #[trigger] covers(domains, others, rule) <==> forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
    by {
        if covers(domains, others, rule) {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h)
                implies (#[trigger] denies_view(others.push(rule), c, h)
                    == denies_view(others, c, h)) by {
                lemma_policy_denies_push(others, rule, c, h);
            }
        }
        if forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
        {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h) && #[trigger] rule_violated_view(rule, c, h)
                implies denies_view(others, c, h) by {
                lemma_policy_denies_push(others, rule, c, h);
                assert(denies_view(others.push(rule), c, h) == denies_view(others, c, h));
            }
        }
    }
}

pub type Renaming = spec_fn(FieldView, ValueView) -> ValueView;
pub type Values = spec_fn(FieldView, ValueView) -> bool;

pub open spec fn rename_record(f: Renaming, r: RecordView) -> RecordView {
    Map::new(r.dom(), |k: FieldView| f(k, r[k]))
}

pub open spec fn rename_history(f: Renaming, h: Seq<RecordView>) -> Seq<RecordView> {
    h.map_values(|e: RecordView| rename_record(f, e))
}

pub open spec fn pair_values(c: RecordView, h: Seq<RecordView>) -> Values {
    |k: FieldView, v: ValueView| (c.contains_key(k) && c[k] == v) ||
        exists|i: int| 0 <= i < h.len() && (#[trigger] h[i]).contains_key(k) && h[i][k] == v
}

pub open spec fn renaming_ok(f: Renaming, vals: Values, rows: HeadView) -> bool {
    &&& forall|k: FieldView, x: ValueView, y: ValueView| vals(k,x) && vals(k,y) ==>
        (#[trigger] f(k,x) == #[trigger] f(k,y) <==> x == y)
    &&& forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] rows.contains((k,PatternView::Constant(v))) ==> (f(k,x) == v <==> x == v)
}

pub open spec fn values_in(r: RecordView, vals: Values) -> bool {
    forall|k: FieldView| #[trigger] r.contains_key(k) ==> vals(k,r[k])
}

spec fn relation(f: Renaming, vals: Values) -> spec_fn(RecordView, RecordView) -> bool {
    |a: RecordView, b: RecordView| values_in(a, vals) && b == rename_record(f,a)
}

proof fn child_constants(parts: Seq<HeadView>, i: int, f: Renaming, vals: Values)
    requires 0 <= i < parts.len(), renaming_ok(f,vals,parts.flatten()),
    ensures renaming_ok(f,vals,parts[i]),
{
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] parts[i].contains((k,PatternView::Constant(v))) implies (f(k,x) == v <==> x == v) by {
        dsl::lemma_flatten_contains(parts,(k,PatternView::Constant(v)));
    }
}

pub proof fn lemma_test_rename(t: TestView, head: HeadView, c: RecordView, e: RecordView, f: Renaming, vals: Values)
    requires renaming_ok(f,vals,test_occurrences(t)), values_in(c,vals), values_in(e,vals),
    ensures test_sem(t,head,c,e) == test_sem(t,head,rename_record(f,c),rename_record(f,e)),
    decreases t,
{
    match t {
        TestView::Atom {comparison,pattern} => {
            dsl::lemma_test_occurrences(t);
            let k = pattern.field;
            if e.contains_key(k) {
                assert(vals(k,e[k]));
                match pattern.pattern {
                    PatternView::Constant(v) => { assert(test_occurrences(t)[0] == (k,PatternView::Constant(v))); assert(test_occurrences(t).contains((k,PatternView::Constant(v)))); },
                    PatternView::Variable(_) => { if c.contains_key(k) { assert(vals(k,c[k])); } },
                }
            }
        },
        TestView::And(xs) | TestView::Or(xs) => {
            let parts = test_child_occurrences(xs);
            assert forall|i: int| 0 <= i < xs.len() implies test_sem(#[trigger] xs[i],head,c,e) ==
                test_sem(xs[i],head,rename_record(f,c),rename_record(f,e)) by {
                child_constants(parts,i,f,vals);
                lemma_test_rename(xs[i],head,c,e,f,vals);
            }
        },
        _ => {},
    }
}

proof fn lang_rename(re: RegexView, head: HeadView, c: RecordView, w: Seq<RecordView>, rw: Seq<RecordView>, f: Renaming, vals: Values)
    requires renaming_ok(f,vals,regex_occurrences(re)), values_in(c,vals), enc::pointwise(w,rw,relation(f,vals)),
    ensures lang(re,head,c,w) == lang(re,head,rename_record(f,c),rw),
    decreases re,
{
    let rc = rename_record(f,c);
    let rel = relation(f,vals);
    match re {
        RegexView::Test(t) => if w.len() == 1 {
            assert(rel(w[0],rw[0]));
            lemma_test_rename(t,head,c,w[0],f,vals);
        },
        RegexView::Union(xs) | RegexView::Intersect(xs) | RegexView::Concat(xs) => {
            let parts = regex_child_occurrences(xs);
            let left = |i:int, h:Seq<RecordView>| lang(xs[i],head,c,h);
            let right = |i:int, h:Seq<RecordView>| lang(xs[i],head,rc,h);
            assert forall|i:int,h:Seq<RecordView>,rh:Seq<RecordView>| 0 <= i < xs.len() &&
                #[trigger] enc::pointwise(h,rh,rel) implies (#[trigger] left(i,h) == right(i,rh)) by {
                child_constants(parts,i,f,vals);
                lang_rename(xs[i],head,c,h,rh,f,vals);
            }
            if re is Concat {
                enc::lemma_partition_language(w,rw,rel,Some(xs.len()),left,right);
                assert(lang(re,head,c,w) == enc::partitioned(w,Some(xs.len()),left));
                assert(lang(re,head,rc,rw) == enc::partitioned(rw,Some(xs.len()),right));
            } else {
                assert forall|i:int| 0 <= i < xs.len() implies lang(#[trigger] xs[i],head,c,w) == lang(xs[i],head,rc,rw) by {
                    assert(left(i,w) == right(i,rw));
                }
            }
        },
        RegexView::Not(b) => lang_rename(*b,head,c,w,rw,f,vals),
        RegexView::Star(b) => {
            let left = |_:int,h:Seq<RecordView>| lang(*b,head,c,h);
            let right = |_:int,h:Seq<RecordView>| lang(*b,head,rc,h);
            assert forall|i:int,h:Seq<RecordView>,rh:Seq<RecordView>| 0 <= i &&
                #[trigger] enc::pointwise(h,rh,rel) implies (#[trigger] left(i,h) == right(i,rh)) by {
                lang_rename(*b,head,c,h,rh,f,vals);
            }
            enc::lemma_partition_language(w,rw,rel,None,left,right);
        },
        _ => {},
    }
}

pub proof fn lemma_violation_rename(rule: RuleView, c: RecordView, h: Seq<RecordView>, f: Renaming)
    requires renaming_ok(f,pair_values(c,h),rule_occurrences(rule)),
    ensures rule_violated_view(rule,c,h) == rule_violated_view(rule,rename_record(f,c),rename_history(f,h)),
{
    let vals = pair_values(c,h);
    let occ = rule_occurrences(rule);
    let rc = rename_record(f,c);
    assert forall|i: int| 0 <= i < rule.head.len() implies (c.contains_key((#[trigger] rule.head[i]).0) &&
        head_pattern_matches(rule.head[i].1,c[rule.head[i].0])) == (rc.contains_key(rule.head[i].0) &&
        head_pattern_matches(rule.head[i].1,rc[rule.head[i].0])) by {
        let (k,p) = rule.head[i];
        assert(occ[i] == (k,p));
        assert(occ.contains((k,p)));
        if c.contains_key(k) { assert(vals(k,c[k])); }
    }
    let tail = regex_occurrences(rule.tail);
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] tail.contains((k,PatternView::Constant(v))) implies (f(k,x) == v <==> x == v) by {
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(rule.head,tail,(k,PatternView::Constant(v)));
    }
    assert forall|i:int| 0 <= i < h.len() implies values_in(#[trigger] h[i], vals) by {
        assert forall|k: FieldView| #[trigger] h[i].contains_key(k) implies vals(k,h[i][k]) by {
            assert(exists|j:int| 0 <= j < h.len() && (#[trigger] h[j]).contains_key(k) && h[j][k] == h[i][k]);
        }
    }
    assert(enc::pointwise(h,rename_history(f,h),relation(f,vals)));
    lang_rename(rule.tail,rule.head,c,h,rename_history(f,h),f,vals);
}

pub open spec fn stmt_genericity() -> bool {
    forall|r: RuleView,c: RecordView,h: Seq<RecordView>,f: Renaming| renaming_ok(f,pair_values(c,h),rule_occurrences(r)) ==>
        rule_violated_view(r,c,h) == #[trigger] rule_violated_view(r,rename_record(f,c),rename_history(f,h))
}

pub proof fn theorem_genericity()
    ensures stmt_genericity(),
{
    assert forall|r: RuleView,c: RecordView,h: Seq<RecordView>,f: Renaming| renaming_ok(f,pair_values(c,h),rule_occurrences(r)) implies
        rule_violated_view(r,c,h) == #[trigger] rule_violated_view(r,rename_record(f,c),rename_history(f,h)) by {
        lemma_violation_rename(r,c,h,f);
    }
}
} // verus!

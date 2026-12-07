//! Fresh capacity gives a well-typed instance of a sparse symbolic counterexample;
//! all witnesses use actual strings and values rather than a surjectivity hypothesis.

use crate::spec::questions::*;
use alloc::{string::String, vec::Vec};
use history_syntax::spec::records::*;
use history_syntax::{MAX_ARITY, Record, Ty, Value};
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::map::group_map_lemmas,
    vstd::set::group_set_lemmas, vstd::iset::group_iset_lemmas};

pub proof fn lemma_fresh_used_finite(cex: CexView, field: FieldView)
    ensures fresh_used(cex, field).finite(),
{
    broadcast use vstd::set::lemma_to_iset_finite, vstd::prelude::Seq::to_set_ensures;
    let rows = cex.history.to_set().insert(cex.candidate).to_iset();
    let number = |r: SymbolicRecordView| match symbol_at(r, field) {
        Some(SymbolicView::Fresh(n)) => n, _ => 0nat,
    };
    rows.lemma_map_finite(number);
    assert forall|n: nat| fresh_used(cex, field).contains(n) implies rows.map(number).contains(n) by {
        let r = if uses(cex.candidate, field, n) { cex.candidate } else {
            let j = choose|j: int| 0 <= j < cex.history.len() && #[trigger] uses(cex.history[j], field, n);
            assert(cex.history.to_set().contains(cex.history[j]));
            cex.history[j]
        };
        assert(rows.contains(r) && number(r) == n);
    }
    vstd::iset_lib::lemma_iset_subset_finite(rows.map(number), fresh_used(cex, field));
}

/// The index in a finite enumeration supplies the injection needed for a fresh choice.
proof fn lemma_choice_from_capacity(d: DomainsView, known: KnownView, cex: CexView, k: FieldView)
    -> (f: spec_fn(nat) -> Value)
    requires fresh_capacity(d, known, k, fresh_used(cex, k).len()),
    ensures field_choice_ok(d, known, cex, k, f),
{
    let used = fresh_used(cex, k);
    lemma_fresh_used_finite(cex, k);
    let keys = used.to_seq();
    used.lemma_to_seq_len();
    used.lemma_to_seq_to_set_id();
    keys.to_set_ensures();
    let (t, pool) = choose|t: Ty, vs: Seq<Value>| #[trigger] fresh_pool(vs, used.len(), t, known[k], domain_at(d, k));
    let f = |n: nat| pool[keys.index_of(n)];
    assert forall|n: nat| #[trigger] used.contains(n) implies fresh_value(f(n), t, known[k], domain_at(d, k)) by {
        assert(keys.to_set().contains(n));
        assert(0 <= keys.index_of(n) < keys.len());
    }
    assert forall|m: nat, n: nat| #![trigger used.contains(m), used.contains(n)]
        used.contains(m) && used.contains(n) && m != n implies f(m)@ != f(n)@ by {
        assert(keys.to_set().contains(m) && keys.to_set().contains(n));
        let a = keys.index_of(m);
        let b = keys.index_of(n);
        assert(keys[a] == m && keys[b] == n);
        if a < b { assert(pool[a]@ != pool[b]@); } else { assert(pool[b]@ != pool[a]@); }
    }
    assert(choice_ok(f, used, known[k], domain_at(d, k), t));
    f
}

pub proof fn lemma_admissible_from_capacity(d: DomainsView, known: KnownView, cex: CexView) -> (f: FreshChoice)
    requires cex_wf(d, known, cex), capacity_for(d, known, cex),
    ensures admissible(d, known, cex, f),
{
    assert forall|k: FieldView| known.contains_key(k) implies
        exists|g: spec_fn(nat) -> Value| #[trigger] field_choice_ok(d, known, cex, k, g) by {
        lemma_choice_from_capacity(d, known, cex, k);
    }
    |k: FieldView| choose|g: spec_fn(nat) -> Value| field_choice_ok(d, known, cex, k, g)
}

/// Pointwise reconstruction: including the negative case ensures that neither fresh choices
/// nor unregistered slots introduce a spurious field.
pub proof fn lemma_event_of_at(row: SymbolicRecordView, f: FreshChoice, k: FieldView)
    requires field_names(row).no_duplicates(),
    ensures match symbol_at(row, k) {
        None => !event_of(row, f).contains_key(k),
        Some(s) => event_of(row, f).contains_key(k) && event_of(row, f)[k] == value_of(s, f(k))@,
    },
{
    let names = field_names(row);
    let rows = rows_of(row, f);
    assert(field_names(rows) =~= names);
    names.to_set_ensures();
    if names.contains(k) {
        let i = names.index_of(k);
        assert(rows[i].0@ == k);
        let pred = named::<Value>(k);
        rows.lemma_filter_contains(pred, i);
        let hits = rows_at(rows, k);
        assert(hits.contains(rows[i]));
        assert(hits.len() > 0);
        rows.lemma_filter_pred(pred, 0);
        assert(hits.contains(hits[0]));
        rows.lemma_filter_contains_rev(pred, hits[0]);
        let j = rows.index_of(hits[0]);
        assert(rows[j] == hits[0]);
        assert(names[j] == names[i]);
        assert(j == i);
    }
}

/// Bounded sequences of concrete pairs have real array representatives. In particular,
/// this does not assume that an arbitrary sequence is the view of a Rust vector.
proof fn lemma_row_buffer(rows: Seq<(String, Value)>) -> (buf: RowBuffer)
    requires rows.len() <= MAX_ARITY,
    ensures buf@.take(rows.len() as int) == rows,
    decreases rows.len(),
{
    if rows.len() == 0 {
        let b: RowBuffer = arbitrary();
        assert(b@.take(0) =~= rows);
        b
    } else {
        let prev = lemma_row_buffer(rows.drop_last());
        let i = rows.len() - 1;
        let b = vstd::array::spec_array_update(prev, i, rows[i]);
        vstd::array::axiom_spec_array_update(prev, i, rows[i]);
        assert forall|j: int| 0 <= j < rows.len() implies #[trigger] b@[j] == rows[j] by {
            if j < i { assert(prev@.take(i)[j] == rows.drop_last()[j]); }
        }
        assert(b@.take(rows.len() as int) =~= rows);
        b
    }
}

/// A concrete row witness can be materialized by the public constructor, without a
/// surjectivity axiom about sequences, `String`, or `Record`.
pub fn materialize_rows(buf: RowBuffer, len: usize) -> (r: Record)
    requires len <= MAX_ARITY, field_names(buf@.take(len as int)).no_duplicates(),
    ensures r@ == fields_view(buf@.take(len as int)), record_wf(r),
{
    let ghost input = buf@.take(len as int);
    let mut buf = buf;
    let mut rows = Vec::with_capacity(len);
    let mut i = 0;
    while i < len
        invariant i <= len <= MAX_ARITY, input.len() == len, field_names(input).no_duplicates(),
            rows@ == input.take(i as int), forall|j: int| i <= j < len ==> #[trigger] buf@[j] == input[j],
        decreases len - i,
    {
        let mut row = (String::new(), Value::Int(0));
        core::mem::swap(&mut buf[i], &mut row);
        rows.push(row);
        proof { assert(rows@ =~= input.take(i + 1)); }
        i += 1;
    }
    proof {
        history_syntax::verify::records::lemma_vec_field_input(rows);
        assert(rows@ =~= input);
        assert(field_input(rows, input));
        assert(convert_fields(input) =~= input);
    }
    let r = Record::new(rows);
    proof {
        field_names(input).unique_seq_to_set();
        assert(field_names(r.field_seq()).to_set() == r@.dom());
        field_names(r.field_seq()).lemma_no_dup_set_cardinality();
    }
    r
}

pub open spec fn instance_env(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice) -> TyMap {
    Map::new(known.dom(), |k: FieldView| choose|t: Ty| #[trigger] choice_ok(f(k), fresh_used(cex, k), known[k], domain_at(d,k), t))
}

proof fn lemma_row_instance(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice, row: SymbolicRecordView)
    requires admissible(d, known, cex, f), row == cex.candidate || cex.history.contains(row),
    ensures realizable(event_of(row, f)), event_in(d, event_of(row, f)),
        ty_le(record_ty(event_of(row, f)), instance_env(d, known, cex, f)),
{
    if row != cex.candidate {
        let j = cex.history.index_of(row);
        assert(symbolic_row_wf(d, known, cex.history[j]));
    }
    let rows = rows_of(row, f);
    let names = field_names(row);
    assert(field_names(rows) =~= names);
    let buf = lemma_row_buffer(rows);
    let len = rows.len() as usize;
    assert(fields_view(buf@.take(len as int)) == event_of(row, f));
    assert(realizable(event_of(row, f)));
    let e = event_of(row, f);
    assert forall|k: FieldView| #[trigger] domain_at(d, k) is Some implies
        e.contains_key(k) && in_domain(domain_at(d, k), e[k]) by {
        lemma_event_of_at(row, f, k);
        assert(symbol_at(row, k) matches Some(SymbolicView::Constant(_)));
    }
    let env = instance_env(d, known, cex, f);
    names.to_set_ensures();
    assert forall|k: FieldView| #[trigger] record_ty(e).contains_key(k) implies env.contains_key(k) && env[k] == value_ty(e[k]) by {
        lemma_event_of_at(row, f, k);
        assert(names.to_set().contains(k));
        assert(field_choice_ok(d, known, cex, k, f(k)));
        let t = env[k];
        assert(choice_ok(f(k), fresh_used(cex, k), known[k], domain_at(d,k), t));
        match symbol_at(row, k) {
            Some(SymbolicView::Fresh(n)) => {
                if row != cex.candidate { assert(uses(cex.history[cex.history.index_of(row)], k, n)); }
                assert(fresh_used(cex, k).contains(n));
            },
            _ => {},
        }
    }
}

/// Every admissible interpretation is a domain-respecting, well-typed instance. Its
/// row witnesses are concrete and contain exactly the fields of the symbolic records.
pub proof fn lemma_instance_from_choice(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice)
    requires admissible(d, known, cex, f),
    ensures ({
        let c = event_of(cex.candidate, f);
        let h = history_of(cex, f);
        &&& instantiates(cex, f, c, h) && in_domains(d, c, h) && realizable(c)
        &&& forall|i: int| 0 <= i < h.len() ==> #[trigger] realizable(h[i])
        &&& lub_exists(h.push(c).map_values(|r: RecordView| record_ty(r)))
    }),
{
    let c = event_of(cex.candidate, f);
    let h = history_of(cex, f);
    let env = instance_env(d, known, cex, f);
    lemma_row_instance(d, known, cex, f, cex.candidate);
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] realizable(h[i]) && event_in(d, h[i]) && ty_le(record_ty(h[i]), env) by {
        assert(cex.history.contains(cex.history[i]));
        lemma_row_instance(d, known, cex, f, cex.history[i]);
    }
    let types = h.push(c).map_values(|r: RecordView| record_ty(r));
    assert forall|i: int| 0 <= i < types.len() implies ty_le(#[trigger] types[i], env) by {
        if i < h.len() { assert(realizable(h[i])); }
    }
    assert(upper_bound(types, env));
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] event_in(d, h[i]) by { assert(realizable(h[i])); }
}

pub proof fn lemma_capacity_gives_instance(d: DomainsView, known: KnownView, cex: CexView)
    requires cex_wf(d, known, cex), capacity_for(d, known, cex),
    ensures cex_has_instance(d, known, cex),
{
    let f = lemma_admissible_from_capacity(d, known, cex);
    lemma_instance_from_choice(d, known, cex, f);
    assert(instantiates(cex, f, event_of(cex.candidate, f), history_of(cex, f)));
}

/// Changing representatives never changes the candidate case: absence stays absent,
/// constants stay fixed, and a fresh value never equals any registered constant.
pub proof fn lemma_choice_profile(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice, g: FreshChoice)
    requires admissible(d, known, cex, f), admissible(d, known, cex, g),
    ensures same_profile(known, event_of(cex.candidate, f), event_of(cex.candidate, g)),
{
    let row = cex.candidate;
    let c = event_of(row, f);
    let c2 = event_of(row, g);
    assert forall|k: FieldView| #[trigger] known.contains_key(k) implies
        c.contains_key(k) == c2.contains_key(k) && (c.contains_key(k) ==>
            forall|v: ValueView| #[trigger] known[k].contains(v) ==> (c[k] == v) == (c2[k] == v)) by {
        lemma_event_of_at(row, f, k);
        lemma_event_of_at(row, g, k);
        if let Some(SymbolicView::Fresh(n)) = symbol_at(row, k) {
            assert(fresh_used(cex, k).contains(n));
            assert(field_choice_ok(d, known, cex, k, f(k)) && field_choice_ok(d, known, cex, k, g(k)));
            let t = choose|t: Ty| #[trigger] choice_ok(f(k), fresh_used(cex, k), known[k], domain_at(d,k), t);
            let u = choose|u: Ty| #[trigger] choice_ok(g(k), fresh_used(cex, k), known[k], domain_at(d,k), u);
        }
    }
}

/// A minimum history length established for one representative holds for every
/// admissible instance of that candidate case.
pub proof fn lemma_minimum_for_all_choices(d: DomainsView, known: KnownView, cex: CexView, f: FreshChoice, fails: Question)
    requires admissible(d, known, cex, f), shortest_in_case(d, known, event_of(cex.candidate,f), cex.history.len(), fails),
    ensures minimal_in_case(d, known, cex, fails),
{
    let first = event_of(cex.candidate, f);
    assert forall|g: FreshChoice, c: RecordView, h: Seq<RecordView>| admissible(d, known, cex, g)
        && #[trigger] instantiates(cex, g, c, h) implies shortest_in_case(d, known, c, cex.history.len(), fails) by {
        lemma_choice_profile(d, known, cex, f, g);
        assert forall|c2: RecordView, h2: Seq<RecordView>| in_domains(d, c2, h2) && h2.len() < cex.history.len()
            && same_profile(known, c, c2) implies !#[trigger] fails(c2,h2) by {
            assert(same_profile(known, first, c2));
        }
    }
}

/// Every known present constant can block at most one element of an injective range.
/// Absence is always known but cannot block any present value.
pub proof fn lemma_fresh_capacity_range(d: DomainsView, known: KnownView, field: FieldView,
    k: nat, t: Ty, embed: spec_fn(int) -> Value, size: nat)
    requires known.contains_key(field), domain_at(d, field) is None, all_of_type(known[field], t),
        known[field].len() + k <= size,
        forall|a: int, b: int| 0 <= a < size && 0 <= b < size ==> ((#[trigger] embed(a))@ == (#[trigger] embed(b))@ <==> a == b),
        forall|a: int| 0 <= a < size ==> value_ty((#[trigger] embed(a))@) == t,
    ensures fresh_capacity(d, known, field, k),
{
    broadcast use {vstd::set::lemma_to_iset_len, vstd::set::lemma_to_iset_finite,
        vstd::iset_lib::group_iset_properties, vstd::prelude::Seq::to_set_ensures};
    let fixed = known[field];
    let codes = vstd::iset_lib::set_int_range(0, size as int);
    vstd::iset_lib::lemma_int_range(0, size as int);
    let blocked = codes.filter(|n: int| fixed.contains(embed(n)@));
    codes.lemma_len_filter(|n: int| fixed.contains(embed(n)@));
    let view = |n: int| embed(n)@;
    assert(blocked.injective_on(view));
    vstd::iset_lib::lemma_map_size(blocked, blocked.map(view), view);
    assert forall|v: ValueView| #[trigger] blocked.map(view).contains(v) implies fixed.to_iset().contains(v) by {
        let n = choose|n: int| blocked.contains(n) && view(n) == v;
    }
    vstd::iset_lib::lemma_len_subset(blocked.map(view), fixed.to_iset());
    let free = codes.difference(blocked);
    assert(codes.intersect(blocked) =~= blocked);
    assert(free.len() == size - blocked.len());
    assert(free.len() >= k);
    let all = free.to_seq();
    free.lemma_to_seq_len();
    free.lemma_to_seq_no_duplicates();
    free.lemma_to_seq_to_set_id();
    let vs = Seq::new(k, |a: int| embed(all[a]));
    assert forall|a: int| 0 <= a < k implies free.contains(#[trigger] all[a]) by {
        assert(all.to_set().contains(all[a]));
    }
    assert forall|a: int, b: int| 0 <= a < b < k implies (#[trigger] vs[a])@ != (#[trigger] vs[b])@ by {
        assert(all[a] != all[b] && codes.contains(all[a]) && codes.contains(all[b]));
    }
    assert forall|a: int| 0 <= a < k implies fresh_value(#[trigger] vs[a], t, fixed, domain_at(d, field)) by {
        assert(codes.contains(all[a]) && !blocked.contains(all[a]));
    }
    assert(fresh_pool(vs, k, t, fixed, domain_at(d, field)));
}

/// All 2^64 `i64` values are representable by `Value::Int`, including both endpoints.
/// This single bound covers the former 8-, 16-, 32-, and 64-bit coordinate capacities.
pub proof fn lemma_fresh_capacity_int(d: DomainsView, known: KnownView, field: FieldView, k: nat)
    requires known.contains_key(field), domain_at(d, field) is None, all_of_type(known[field], Ty::Int),
        known[field].len() + k <= 0x1_0000_0000_0000_0000,
    ensures fresh_capacity(d, known, field, k),
{
    lemma_fresh_capacity_range(d, known, field, k, Ty::Int, |a: int| Value::Int((a + i64::MIN) as i64), 0x1_0000_0000_0000_0000);
}

} // verus!

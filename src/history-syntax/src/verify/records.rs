//! Stable field ordering, first-match lookup, and compatibility of ghost type maps.

use crate::record::Value;
use crate::spec::records::*;
use alloc::{string::String, vec::Vec};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use vstd::utf8::encode_utf8;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::map::group_map_lemmas, vstd::set::group_set_lemmas};

pub proof fn lemma_vec_field_input<T>(input: Vec<T>)
    ensures field_input(input, input@),
{
    assert forall|iter: alloc::vec::IntoIter<T>| #[trigger] call_ensures(Vec::<T>::into_iter, (input,), iter)
        implies iter.obeys_prophetic_iter_laws() && iter.remaining() == input@ by {
        assert(iter.remaining() == input@);
    }
}

proof fn bytes_total(a: Seq<u8>, b: Seq<u8>)
    ensures bytes_le(a, b) || bytes_le(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        bytes_total(a.drop_first(), b.drop_first());
    }
}

proof fn bytes_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires bytes_le(a, b), bytes_le(b, c),
    ensures bytes_le(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        bytes_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

pub(crate) proof fn lemma_stable_push<T>(a: Seq<(String,T)>, b: Seq<(String,T)>, row: (String,T))
    requires stable_fields(a,b),
    ensures stable_fields(a.push(row), b.push(row)),
{
    assert forall|f: FieldView| #[trigger] rows_at(a.push(row), f) == #[trigger] rows_at(b.push(row), f) by {
        let pred = named::<T>(f);
        assert(rows_at(a, f) == rows_at(b, f));
        a.lemma_filter_push(row, pred);
        b.lemma_filter_push(row, pred);
    }
}

pub(crate) proof fn lemma_insert_sorted<T>(s: Seq<(String,T)>, pos: int, row: (String,T))
    requires fields_sorted(s), 0 <= pos <= s.len(), pos == 0 || field_le(s[pos-1].0@, row.0@),
        forall|j: int| pos <= j < s.len() ==> !field_le(#[trigger] s[j].0@, row.0@),
    ensures fields_sorted(s.insert(pos, row)), stable_fields(s.push(row), s.insert(pos, row)),
{
    let out = s.insert(pos, row);
    s.insert_ensures(pos, row);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies field_le(#[trigger] out[i].0@, #[trigger] out[j].0@) by {
        if i == pos {
            assert(out[j] == s[j-1]);
            bytes_total(encode_utf8(row.0@), encode_utf8(s[j-1].0@));
        } else if j == pos && i < pos-1 {
            bytes_transitive(encode_utf8(s[i].0@), encode_utf8(s[pos-1].0@), encode_utf8(row.0@));
        } else if j > pos {
            assert(out[j] == s[j-1]);
            if i > pos { assert(out[i] == s[i-1]); }
        }
    }
    let left = s.take(pos);
    let right = s.skip(pos);
    assert(left + right =~= s);
    assert(left.push(row) + right =~= out);
    assert forall|f: FieldView| #[trigger] rows_at(s.push(row), f) == #[trigger] rows_at(out, f) by {
        let pred = named::<T>(f);
        Seq::filter_distributes_over_add(left, right, pred);
        Seq::filter_distributes_over_add(left.push(row), right, pred);
        s.lemma_filter_push(row, pred);
        left.lemma_filter_push(row, pred);
        if row.0@ == f {
            bytes_total(encode_utf8(f), encode_utf8(f));
            assert forall|k: int| 0 <= k < right.len() implies !pred(#[trigger] right[k]) by {
                assert(right[k] == s[pos+k]);
            }
            right.lemma_all_neg_filter_empty(pred);
            assert(rows_at(s.push(row), f) =~= rows_at(out, f));
        }
    }
}

proof fn rows_contain_field(rows: Seq<(String, Value)>, f: FieldView)
    ensures fields_view(rows).contains_key(f) <==> rows_at(rows, f).len() > 0,
{
    let names = field_names(rows);
    let pred = named::<Value>(f);
    names.to_set_ensures();
    assert(fields_view(rows).dom() == names.to_set());
    if names.contains(f) {
        let i = choose|i: int| 0 <= i < names.len() && #[trigger] names[i] == f;
        rows.lemma_filter_contains(pred, i);
        assert(rows.filter(pred).len() > 0);
    } else {
        assert forall|i: int| 0 <= i < rows.len() implies !pred(#[trigger] rows[i]) by {
            assert(names[i] == rows[i].0@);
        }
        rows.lemma_all_neg_filter_empty(pred);
    }
}

pub(crate) proof fn lemma_stable_view(a: Seq<(String, Value)>, b: Seq<(String, Value)>)
    requires stable_fields(a,b),
    ensures fields_view(a) == fields_view(b),
{
    assert forall|f: FieldView| #[trigger] fields_view(a).contains_key(f) <==> #[trigger] fields_view(b).contains_key(f) by {
        rows_contain_field(a, f);
        rows_contain_field(b, f);
    }
    assert(fields_view(a) =~= fields_view(b));
}

pub proof fn lemma_first_field(rows: Seq<(String, Value)>, i: int, f: FieldView)
    requires 0 <= i < rows.len(), rows[i].0@ == f,
        forall|j: int| 0 <= j < i ==> (#[trigger] rows[j]).0@ != f,
    ensures fields_view(rows).contains_key(f), fields_view(rows)[f] == rows[i].1@,
{
    let pred = named::<Value>(f);
    let left = rows.take(i);
    assert(left.all(|r: (String,Value)| !pred(r)));
    left.lemma_all_neg_filter_empty(pred);
    left.lemma_filter_push(rows[i], pred);
    assert(left.push(rows[i]) + rows.skip(i+1) =~= rows);
    Seq::filter_distributes_over_add(left.push(rows[i]), rows.skip(i+1), pred);
    assert(left.push(rows[i]).filter(pred)[0] == rows[i]);
    assert(rows.filter(pred)[0] == rows[i]);
    rows_contain_field(rows, f);
}

/// Agreement on overlapping fields characterizes the existence of a common type environment.
pub proof fn lemma_lub_iff_pairwise(types: Seq<TyMap>)
    ensures lub_exists(types) <==> forall|i: int, j: int| 0 <= i < types.len() && 0 <= j < types.len()
        ==> compatible(#[trigger] types[i], #[trigger] types[j]),
{
    if lub_exists(types) {
        let g = choose|g: TyMap| upper_bound(types, g);
        assert forall|i: int, j: int| 0 <= i < types.len() && 0 <= j < types.len()
            implies compatible(#[trigger] types[i], #[trigger] types[j]) by {
            assert(ty_le(types[i], g) && ty_le(types[j], g));
        }
    } else if forall|i: int, j: int| 0 <= i < types.len() && 0 <= j < types.len()
        ==> compatible(#[trigger] types[i], #[trigger] types[j]) {
        let all_domains = types.map_values(|t: TyMap| t.dom());
        let domains = all_domains.to_set();
        let g = Map::new(domains.flatten(), |f: FieldView| {
            let j = choose|j: int| 0 <= j < types.len() && (#[trigger] types[j]).contains_key(f);
            types[j][f]
        });
        all_domains.to_set_ensures();
        assert forall|i: int| 0 <= i < types.len() implies ty_le(#[trigger] types[i], g) by {
            let a = types[i];
            assert(all_domains[i] == a.dom());
            assert(domains.contains(a.dom()));
            assert forall|f: FieldView| #[trigger] a.contains_key(f) implies g.contains_key(f) && g[f] == a[f] by {
                domains.lemma_flatten_contains(f);
                assert(exists|j: int| 0 <= j < types.len() && (#[trigger] types[j]).contains_key(f));
                let j = choose|j: int| 0 <= j < types.len() && (#[trigger] types[j]).contains_key(f);
                assert(compatible(a, types[j]));
            }
        }
        assert(upper_bound(types, g));
    }
}

} // verus!

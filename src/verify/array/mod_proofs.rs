// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

verus! {

impl Array {
    // Concrete snapshot for callback and comparison contracts, without exposing Vec storage.
    pub closed spec fn elements(&self) -> Seq<Value> {
        self.inner@
    }

    pub(crate) closed spec fn deep_view(&self) -> crate::verify::value_specs::ArrayView
        decreases *self,
    {
        let values = self.inner@;
        Seq::new(
            values.len(),
            |i: int| if 0 <= i < values.len() {
                crate::verify::value_specs::value_view(values[i])
            } else {
                arbitrary()
            },
        )
    }
}

impl View for Array {
    type V = crate::verify::value_specs::ArrayView;

    open(crate) spec fn view(&self) -> Self::V {
        self.deep_view()
    }
}

// Array directly wraps the Vec, so FromSpec can name the concrete result.
impl vstd::std_specs::convert::FromSpecImpl<Vec<Value>> for Array {
    open spec fn obeys_from_spec() -> bool { true }

    closed spec fn from_spec(values: Vec<Value>) -> Array {
        Array { inner: values }
    }
}

impl View for ArrayCursor {
    type V = nat;

    closed spec fn view(&self) -> nat {
        self.index as nat
    }
}

proof fn lemma_array_view_map_values(array: Array)
    ensures
        array@ == array.inner@.map_values(
            |v: Value| crate::verify::value_specs::value_view(v),
        ),
{
    assert(array@ =~= array.inner@.map_values(
        |v: Value| crate::verify::value_specs::value_view(v),
    ));
}

// Mapping both sides of a permutation yields a permutation.
proof fn lemma_map_values_to_multiset<A, B>(s: Seq<A>, t: Seq<A>, f: spec_fn(A) -> B)
    requires
        s.to_multiset() == t.to_multiset(),
    ensures
        s.map_values(f).to_multiset() == t.map_values(f).to_multiset(),
    decreases s.len(),
{
    use vstd::seq_lib::{to_multiset_build, to_multiset_contains, to_multiset_len, to_multiset_remove};
    broadcast use vstd::multiset::group_multiset_axioms;

    if s.len() == 0 {
        to_multiset_len(s);
        to_multiset_len(t);
        assert(s.map_values(f) =~= t.map_values(f));
    } else {
        let x = s.last();
        let s1 = s.drop_last();
        assert(s =~= s1.push(x));
        to_multiset_build(s1, x);
        to_multiset_contains(t, x);
        let j = choose|j: int| 0 <= j < t.len() && t[j] == x;
        let t1 = t.remove(j);
        to_multiset_remove(t, j);
        assert(s1.to_multiset() =~= t1.to_multiset());
        lemma_map_values_to_multiset(s1, t1, f);
        let fs = s.map_values(f);
        let ft = t.map_values(f);
        assert(fs =~= s1.map_values(f).push(f(x)));
        to_multiset_build(s1.map_values(f), f(x));
        assert(ft.remove(j) =~= t1.map_values(f));
        to_multiset_remove(ft, j);
        to_multiset_contains(ft, f(x));
        assert(ft.contains(f(x))) by {
            assert(ft[j] == f(x));
        }
        assert(fs.to_multiset() =~= ft.to_multiset());
    }
}

} // verus!

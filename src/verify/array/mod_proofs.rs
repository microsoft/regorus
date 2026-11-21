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

impl View for ArrayCursor {
    type V = nat;

    closed spec fn view(&self) -> nat {
        self.index as nat
    }
}

proof fn lemma_array_sort_preserves_views()
    ensures
        forall|before: Array, after: Array| #![trigger
            crate::verify::slice_assumptions::sort_ensures(before.inner@, after.inner@)
        ] crate::verify::slice_assumptions::sort_ensures(before.inner@, after.inner@) ==>
            exists|positions: Seq<int>| crate::verify::slice_assumptions::permutation_ensures(
                before@, after@, positions,
            ),
{
    use crate::verify::slice_assumptions::permutation_ensures;
    assert forall|before: Array, after: Array| #![trigger
        crate::verify::slice_assumptions::sort_ensures(before.inner@, after.inner@)
    ] crate::verify::slice_assumptions::sort_ensures(before.inner@, after.inner@) implies
        exists|positions: Seq<int>| permutation_ensures(before@, after@, positions)
    by {
        let positions = choose|positions: Seq<int>|
            permutation_ensures(before.inner@, after.inner@, positions);
        assert(permutation_ensures(before@, after@, positions));
    }
}

} // verus!

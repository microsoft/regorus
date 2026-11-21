// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use core::cmp::Ordering;
use vstd::std_specs::cmp::PartialOrdSpec;

pub open spec fn permutation_ensures<T>(
    before: Seq<T>,
    after: Seq<T>,
    positions: Seq<int>,
) -> bool {
    &&& after.len() == before.len()
    &&& positions.len() == before.len()
    &&& positions.no_duplicates()
    &&& forall|i: int| #![trigger positions[i]] 0 <= i < after.len() ==> {
        &&& 0 <= positions[i] < before.len()
        &&& after[i] == before[positions[i]]
    }
}

pub open spec fn sort_ensures<T: Ord>(before: Seq<T>, after: Seq<T>) -> bool {
    let less = |a: T, b: T| a.partial_cmp_spec(&b) == Some(Ordering::Less);
    // Equal keys need not be concretely identical (for example, distinct Rcs).
    exists|positions: Seq<int>| {
        &&& permutation_ensures(before, after, positions)
        &&& vstd::laws_cmp::obeys_cmp::<T>() ==> {
            &&& forall|i: int, j: int| #![trigger after[i], after[j]]
                0 <= i < j < after.len() ==> !less(after[j], after[i])
            // The sort is stable
            &&& forall|i: int, j: int| #![trigger positions[i], positions[j]]
                0 <= i < j < after.len()
                    && !less(after[i], after[j]) && !less(after[j], after[i])
                    ==> positions[i] < positions[j]
        }
    }
}

// Missing from pinned vstd. Rust's stable sort uses PartialOrd::lt and preserves
// every element on normal return. Ordering and stability require a modeled,
// lawful comparison; do not assume these laws for an arbitrary Ord implementation.
pub assume_specification<T: Ord>[ <[T]>::sort ](slice: &mut [T])
    ensures
        sort_ensures(old(slice)@, final(slice)@),
;

} // verus!

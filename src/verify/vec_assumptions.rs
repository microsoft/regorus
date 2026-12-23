// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use alloc::vec::Vec;
use core::alloc::Allocator;
use vstd::std_specs::iter::IteratorSpec;

#[verifier::prophetic]
pub open spec fn extend_ensures<T, I: IntoIterator<Item = T>>(
    before: Seq<T>,
    after: Seq<T>,
    iter: I,
) -> bool {
    &&& before.is_prefix_of(after)
    &&& exists|initial: I::IntoIter| {
        &&& #[trigger] call_ensures(I::into_iter, (iter,), initial)
        &&& initial.obeys_prophetic_iter_laws() ==> {
            &&& initial.produces().len() == initial.remaining().len()
            &&& initial.produces().all(|produced: bool| produced)
            &&& after == before + initial.remaining()
        }
    }
}

// Like vstd's FromIterator contract, relate the result to an actual into_iter
// outcome rather than assuming an arbitrary iterator has deterministic contents.
pub assume_specification<T, A: Allocator, I: IntoIterator<Item = T>>[
    <Vec<T, A> as Extend<T>>::extend
](vec: &mut Vec<T, A>, iter: I)
    ensures
        extend_ensures(old(vec)@, final(vec)@, iter),
;

#[verifier::prophetic]
pub open spec fn retain_requires<T, F: FnMut(&T) -> bool>(
    before: Seq<T>,
    predicate: F,
) -> bool {
    forall|i: int| #![trigger before[i]]
        0 <= i < before.len() ==> predicate.requires((&before[i],))
}

pub open spec fn retain_ensures<T>(before: Seq<T>, after: Seq<T>) -> bool {
    exists|keep: Seq<bool>| {
        &&& keep.len() == before.len()
        &&& after == before.filter_index(|i: int| 0 <= i < keep.len() && keep[i])
    }
}

// Rust calls the predicate once per original element, in order, and keeps the
// accepted elements in their original order. Verified closures cannot mutate their
// captures, so requiring the predicate's precondition for every original element
// covers each call. This specification nevertheless accepts any FnMut, including
// unverified predicates whose captured state changes between calls, so it promises
// only an order-preserving subsequence rather than relating each kept element to
// the predicate's `ensures`.
// TODO: Once Verus can specify FnMut state transitions, relate each keep bit to the
// predicate call that produced it.
pub assume_specification<T, A: Allocator, F: FnMut(&T) -> bool>[
    Vec::<T, A>::retain
](vec: &mut Vec<T, A>, predicate: F)
    requires
        retain_requires(old(vec)@, predicate),
    ensures
        retain_ensures(old(vec)@, final(vec)@),
;

} // verus!

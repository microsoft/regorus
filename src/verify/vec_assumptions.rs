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

#[verifier::prophetic]
pub open spec fn retain_ensures<T, F: FnMut(&T) -> bool>(
    before: Seq<T>,
    after: Seq<T>,
    predicate: F,
) -> bool {
    exists|keep: Seq<bool>| {
        &&& keep.len() == before.len()
        &&& forall|i: int| #![trigger keep[i]] 0 <= i < before.len() ==>
            predicate.ensures((&before[i],), keep[i])
        &&& after == before.filter_index(|i: int| 0 <= i < keep.len() && keep[i])
    }
}

// Rust calls the predicate once per original element, in order, and retains
// the accepted elements in their original order. Do not model FnMut as a pure filter.
// TODO: Verus doesn't currently support reasoning about mutating closures changing
// their internal state. When it does, this specification should be fixed to account
// for that. In the meantime, we should only call `retain` from verified code
// with predicates that cannot change their internal state.
pub assume_specification<T, A: Allocator, F: FnMut(&T) -> bool>[
    Vec::<T, A>::retain
](vec: &mut Vec<T, A>, predicate: F)
    requires
        retain_requires(old(vec)@, predicate),
    ensures
        retain_ensures(old(vec)@, final(vec)@, predicate),
;

} // verus!

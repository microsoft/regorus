// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use core::alloc::AllocatorClone;
use core::clone::CloneToUninit;
use crate::Rc;

#[verifier::external_trait_specification]
pub trait ExCloneToUninit {
    type ExternalTraitSpecificationFor: CloneToUninit;
}

// vstd does not specify ptr_eq. Sharing an allocation implies equal payloads;
// the converse is not required (equal values may have separate allocations).
pub assume_specification<T: ?Sized, A: core::alloc::Allocator>[
    Rc::<T, A>::ptr_eq
](a: &Rc<T, A>, b: &Rc<T, A>) -> (result: bool)
    ensures
        result ==> &**a == &**b,
;

// make_mut also accepts unsized CloneToUninit types. For sized Clone types,
// its copy-on-write result follows Clone's contract or retains the original.
pub uninterp spec fn make_mut_clone<T: ?Sized>(original: &T, result: &T) -> bool;

pub broadcast axiom fn axiom_make_mut_clone<T: Clone>(original: &T, result: &T)
    ensures
        #[trigger] make_mut_clone(original, result) ==>
            original == result || cloned::<T>(*original, *result),
;

pub assume_specification<T: ?Sized + CloneToUninit, A: AllocatorClone>[
    Rc::<T, A>::make_mut
](value: &mut Rc<T, A>) -> (result: &mut T)
    ensures
        make_mut_clone(&**old(value), &*result),
        &**final(value) == &*final(result),
;

} // verus!

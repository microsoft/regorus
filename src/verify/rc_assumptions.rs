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

#[verifier::external_trait_specification]
pub trait ExAllocatorClone: core::alloc::Allocator + Clone {
    type ExternalTraitSpecificationFor: AllocatorClone;
}

// A local Clone declaration lets the specifications below import Rc/Arc's
// allocator-generic impls, needed to check AllocatorClone's supertraits.
#[verifier::external_trait_specification]
pub trait ExClone: Sized {
    type ExternalTraitSpecificationFor: Clone;
}

pub assume_specification<T: ?Sized, A: AllocatorClone>[
    <alloc::rc::Rc<T, A> as Clone>::clone
](value: &alloc::rc::Rc<T, A>) -> alloc::rc::Rc<T, A>;

pub assume_specification<T: ?Sized, A: AllocatorClone>[
    <alloc::sync::Arc<T, A> as Clone>::clone
](value: &alloc::sync::Arc<T, A>) -> alloc::sync::Arc<T, A>;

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

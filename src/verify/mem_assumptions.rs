// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

// mem::take moves out the original value and replaces it with T::default().
// Use the Default contract rather than assuming an arbitrary T has an empty value.
pub assume_specification<T: Default>[ core::mem::take ](value: &mut T) -> (result: T)
    ensures
        result == *old(value),
        call_ensures(<T as Default>::default, (), *final(value)),
;

} // verus!

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use core::cmp::Ordering;

// vstd does not yet specify Ordering's equality or is_eq.
pub assume_specification[ <Ordering as PartialEq>::eq ](
    a: &Ordering,
    b: &Ordering,
) -> (result: bool)
    ensures
        result == (*a == *b),
;

pub assume_specification[ Ordering::is_eq ](order: Ordering) -> (result: bool)
    ensures
        result == (order == Ordering::Equal),
;

// vstd specifies bool equality, but not its order or then_some.
pub assume_specification[ <bool as Ord>::cmp ](a: &bool, b: &bool) -> (result: Ordering)
    ensures
        result == if *a == *b {
            Ordering::Equal
        } else if *a {
            Ordering::Greater
        } else {
            Ordering::Less
        },
;

pub assume_specification<T>[ bool::then_some ](condition: bool, value: T) -> (result: Option<T>)
    ensures
        result == if condition { Some(value) } else { None },
;

} // verus!

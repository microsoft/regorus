// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use super::object::Repr;
use super::{Array, Object, Set, Value};
use crate::number::Number;

impl View for Repr {
    type V = crate::verify::value_specs::ObjectView;

    closed spec fn view(&self) -> Self::V {
        (Object { repr: *self })@
    }
}

// All six Clone implementations below are auto-derived. Their scalar, Rc/Arc,
// and container field clones preserve modeled contents; only view equality is assumed.
pub assume_specification[ <Number as Clone>::clone ](value: &Number) -> (result: Number)
    ensures
        result@ == value@,
;

pub assume_specification[ <Value as Clone>::clone ](value: &Value) -> (result: Value)
    ensures
        result@ == value@,
;

pub assume_specification[ <Array as Clone>::clone ](value: &Array) -> (result: Array)
    ensures
        result@ == value@,
;

pub assume_specification[ <Set as Clone>::clone ](value: &Set) -> (result: Set)
    ensures
        result@ == value@,
;

pub assume_specification[ <Object as Clone>::clone ](value: &Object) -> (result: Object)
    ensures
        result@ == value@,
;

pub assume_specification[ <Repr as Clone>::clone ](value: &Repr) -> (result: Repr)
    ensures
        result@ == value@,
;

} // verus!

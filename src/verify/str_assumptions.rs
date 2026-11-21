// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use alloc::string::String;
use crate::Rc;

// vstd does not specify these reference-counted string conversions.
pub assume_specification[ <Rc<str> as From<String>>::from ](s: String) -> (result: Rc<str>)
    ensures
        result@ == s@,
;

pub assume_specification<'a>[ <Rc<str> as From<&'a str>>::from ](s: &str) -> (result: Rc<str>)
    ensures
        result@ == s@,
;

} // verus!

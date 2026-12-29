// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use alloc::string::String;
use crate::Rc;
use core::cmp::Ordering;
use super::value_cmp::bytes_cmp;
use vstd::std_specs::cmp::OrdSpec;
use vstd::string::StringSliceAdditionalSpecFns;

// vstd leaves str's OrdSpec uninterpreted. Rust documents that "Strings are ordered
// lexicographically by their byte values", and implements `str::cmp` as
// `self.as_bytes().cmp(other.as_bytes())`:
// https://doc.rust-lang.org/std/primitive.str.html#impl-Ord-for-str
pub axiom fn axiom_str_cmp()
    ensures
        <str as OrdSpec>::obeys_cmp_spec(),
        forall|a: &str, b: &str| #[trigger]
            a.cmp_spec(b) == bytes_cmp(a.spec_bytes(), b.spec_bytes()),
;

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

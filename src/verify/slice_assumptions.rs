// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use core::cmp::Ordering;
use vstd::std_specs::cmp::OrdSpec;
use super::value_cmp::bytes_cmp;

// vstd exposes slice OrdSpec without its byte-lexicographic meaning.
pub axiom fn axiom_slice_u8_cmp()
    ensures
        <[u8] as OrdSpec>::obeys_cmp_spec(),
        forall|a: &[u8], b: &[u8]| #[trigger]
            a.cmp_spec(b) == bytes_cmp(a@, b@),
;

} // verus!

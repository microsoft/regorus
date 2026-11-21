// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use super::Object;
use vstd::prelude::*;

verus! {

// Verus cannot translate the BTreeMap/boxed-slice repacking or prove that
// Value::Ord preserves the semantic key set during these storage transitions.
pub assume_specification[ Object::freeze ](object: Object) -> (result: Object)
    ensures
        result@ == object@,
;

pub assume_specification[ Object::thaw ](object: &mut Object)
    ensures
        final(object)@ == old(object)@,
;

} // verus!

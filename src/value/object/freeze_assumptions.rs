// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use super::Object;
use vstd::prelude::*;

verus! {

// These storage transitions are not yet body-verified; their contracts
// preserve the semantic key/value set across BTreeMap/boxed-slice repacking.
pub assume_specification[ Object::freeze ](object: Object) -> (result: Object)
    ensures
        result@ == object@,
;

pub assume_specification[ Object::thaw ](object: &mut Object)
    ensures
        final(object)@ == old(object)@,
;

} // verus!

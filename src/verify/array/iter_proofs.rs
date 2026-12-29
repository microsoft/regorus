// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::std_specs::iter::IteratorSpec;

verus! {

impl View for ArrayIter<'_> {
    type V = crate::verify::value_specs::ArrayView;

    closed spec fn view(&self) -> Self::V {
        vstd::std_specs::slice::into_iter_elts(self.inner).map(
            |i: int, value: Value| value@,
        )
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for ArrayIter<'a> {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        IteratorSpec::obeys_prophetic_iter_laws(&self.inner)
    }

    closed spec fn remaining(&self) -> Seq<Self::Item> {
        IteratorSpec::remaining(&self.inner)
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        IteratorSpec::produces(&self.inner)
    }

    closed spec fn decrease(&self) -> Option<nat> {
        IteratorSpec::decrease(&self.inner)
    }

    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        IteratorSpec::peek(&self.inner, index)
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for ArrayIterMut<'a> {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        IteratorSpec::obeys_prophetic_iter_laws(&self.inner)
    }

    #[verifier::prophetic]
    closed spec fn remaining(&self) -> Seq<Self::Item> {
        IteratorSpec::remaining(&self.inner)
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        IteratorSpec::produces(&self.inner)
    }

    closed spec fn decrease(&self) -> Option<nat> {
        IteratorSpec::decrease(&self.inner)
    }

    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        IteratorSpec::peek(&self.inner, index)
    }
}

} // verus!

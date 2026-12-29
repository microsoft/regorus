// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Opaque iterator types for [`Set`].
//!
//! These newtypes wrap the storage backend's iterators so the backend can be
//! swapped without changing any iterator type signatures observed by callers.

use alloc::collections::btree_set;
use core::iter::FusedIterator;

use super::Set;
use crate::value::Value;
use vstd::prelude::verus_verify;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{old, verus_spec, SpecOrd};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// Owned iterator over `Value` elements.
#[derive(Debug)]
pub struct IntoIter {
    pub(super) inner: btree_set::IntoIter<Value>,
}

impl Iterator for IntoIter {
    type Item = Value;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next()
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl DoubleEndedIterator for IntoIter {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.inner.next_back()
    }
}

impl ExactSizeIterator for IntoIter {
    #[inline]
    fn len(&self) -> usize {
        self.inner.len()
    }
}

impl FusedIterator for IntoIter {}

/// Borrowed iterator over `&Value` elements.
#[derive(Debug, Clone)]
#[verus_verify]
#[verus_verify(external_derive)]
pub struct Iter<'a> {
    pub(super) inner: btree_set::Iter<'a, Value>,
}

#[verus_verify]
impl<'a> Iterator for Iter<'a> {
    type Item = &'a Value;
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures
            match result {
                Some(value) => (*old(self)).remaining().len() > 0
                    && value == (*old(self)).remaining()[0]
                    && (*final(self)).remaining() == (*old(self)).remaining().drop_first(),
                None => (*old(self)).remaining().len() == 0
                    && (*final(self)).remaining() == (*old(self)).remaining(),
            },
    ))]
    fn next(&mut self) -> Option<Self::Item> {
        vstd::prelude::proof! {
            assert forall|iter: Iter<'_>| #[trigger] iter.obeys_prophetic_iter_laws()
                == iter.inner.obeys_prophetic_iter_laws() by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.remaining()
                == iter.inner.remaining() by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.produces()
                == iter.inner.produces() by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.decrease()
                == iter.inner.decrease() by {}
        }
        self.inner.next()
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        vstd::prelude::proof! {
            assert(self.obeys_prophetic_iter_laws() == self.inner.obeys_prophetic_iter_laws());
            assert(self.remaining() == self.inner.remaining());
        }
        self.inner.size_hint()
    }
}

impl<'a> DoubleEndedIterator for Iter<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.inner.next_back()
    }
}

impl<'a> ExactSizeIterator for Iter<'a> {
    #[inline]
    fn len(&self) -> usize {
        self.inner.len()
    }
}

impl<'a> FusedIterator for Iter<'a> {}

impl IntoIterator for Set {
    type Item = Value;
    type IntoIter = IntoIter;
    #[inline]
    fn into_iter(mut self) -> Self::IntoIter {
        IntoIter {
            inner: core::mem::take(&mut self.inner).into_iter(),
        }
    }
}

impl<'a> IntoIterator for &'a Set {
    type Item = &'a Value;
    type IntoIter = Iter<'a>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        Iter {
            inner: self.inner.iter(),
        }
    }
}

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Opaque iterator types for [`Object`].

use alloc::collections::btree_map;
use alloc::vec::Vec;
use core::iter::FusedIterator;

use super::{Object, Repr};
use crate::value::Value;
use vstd::prelude::verus_verify;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{int, old, verus_spec, Seq, SpecOrd};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// Owned iterator over `(Value, Value)` entries.
#[derive(Debug)]
pub struct IntoIter {
    pub(super) inner: IntoIterInner,
}

#[derive(Debug)]
pub(super) enum IntoIterInner {
    Empty,
    Frozen(alloc::vec::IntoIter<(Value, Value)>),
    BTree(btree_map::IntoIter<Value, Value>),
}

impl Iterator for IntoIter {
    type Item = (Value, Value);
    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            IntoIterInner::Empty => None,
            IntoIterInner::Frozen(it) => it.next(),
            IntoIterInner::BTree(it) => it.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.inner {
            IntoIterInner::Empty => (0, Some(0)),
            IntoIterInner::Frozen(it) => it.size_hint(),
            IntoIterInner::BTree(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for IntoIter {
    fn len(&self) -> usize {
        match &self.inner {
            IntoIterInner::Empty => 0,
            IntoIterInner::Frozen(it) => it.len(),
            IntoIterInner::BTree(it) => it.len(),
        }
    }
}

impl DoubleEndedIterator for IntoIter {
    fn next_back(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            IntoIterInner::Empty => None,
            IntoIterInner::Frozen(it) => it.next_back(),
            IntoIterInner::BTree(it) => it.next_back(),
        }
    }
}

impl FusedIterator for IntoIter {}

/// Borrowed iterator over `(&Value, &Value)` entries.
#[derive(Debug, Clone)]
#[verus_verify]
#[verus_verify(external_derive)]
pub struct Iter<'a> {
    pub(super) inner: IterInner<'a>,
}

#[derive(Debug, Clone)]
#[verus_verify]
#[verus_verify(external_derive)]
pub(super) enum IterInner<'a> {
    Empty,
    Frozen(core::slice::Iter<'a, (Value, Value)>),
    BTree(btree_map::Iter<'a, Value, Value>),
}

#[verus_verify]
impl<'a> Iterator for Iter<'a> {
    type Item = (&'a Value, &'a Value);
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
            assert forall|iter: Iter<'_>| #[trigger] iter.obeys_prophetic_iter_laws() by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.remaining() == match iter.inner {
                IterInner::Empty => Seq::empty(),
                IterInner::Frozen(it) => it.remaining().map_values(super::entry_refs()),
                IterInner::BTree(it) => it.remaining(),
            } by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.produces()
                == Seq::new(iter.remaining().len(), |i: int| true) by {}
            assert forall|iter: Iter<'_>| #[trigger] iter.decrease() == match &iter.inner {
                IterInner::Empty => Some(0),
                IterInner::Frozen(it) => it.decrease(),
                IterInner::BTree(it) => it.decrease(),
            } by {}
        }
        match &mut self.inner {
            IterInner::Empty => None,
            IterInner::Frozen(it) => it.next().map(
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    result: (&'a Value, &'a Value) => ensures result == (k, v)
                ))]
                |(k, v): &'a (Value, Value)| (k, v),
            ),
            IterInner::BTree(it) => it.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        vstd::prelude::proof! {
            assert(self.obeys_prophetic_iter_laws());
            assert(self.remaining() == match self.inner {
                IterInner::Empty => Seq::empty(),
                IterInner::Frozen(it) => it.remaining().map_values(super::entry_refs()),
                IterInner::BTree(it) => it.remaining(),
            });
        }
        match &self.inner {
            IterInner::Empty => (0, Some(0)),
            IterInner::Frozen(it) => it.size_hint(),
            IterInner::BTree(it) => it.size_hint(),
        }
    }
}

impl<'a> ExactSizeIterator for Iter<'a> {
    fn len(&self) -> usize {
        match &self.inner {
            IterInner::Empty => 0,
            IterInner::Frozen(it) => it.len(),
            IterInner::BTree(it) => it.len(),
        }
    }
}

impl<'a> DoubleEndedIterator for Iter<'a> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            IterInner::Empty => None,
            IterInner::Frozen(it) => it.next_back().map(|(k, v)| (k, v)),
            IterInner::BTree(it) => it.next_back(),
        }
    }
}

impl<'a> FusedIterator for Iter<'a> {}

/// Borrowed iterator over `(&Value, &mut Value)` entries.
#[derive(Debug)]
pub struct IterMut<'a> {
    pub(super) inner: IterMutInner<'a>,
}

#[derive(Debug)]
pub(super) enum IterMutInner<'a> {
    Empty,
    BTree(btree_map::IterMut<'a, Value, Value>),
}

impl<'a> Iterator for IterMut<'a> {
    type Item = (&'a Value, &'a mut Value);
    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            IterMutInner::Empty => None,
            IterMutInner::BTree(it) => it.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.inner {
            IterMutInner::Empty => (0, Some(0)),
            IterMutInner::BTree(it) => it.size_hint(),
        }
    }
}

impl<'a> ExactSizeIterator for IterMut<'a> {
    fn len(&self) -> usize {
        match &self.inner {
            IterMutInner::Empty => 0,
            IterMutInner::BTree(it) => it.len(),
        }
    }
}

impl<'a> DoubleEndedIterator for IterMut<'a> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            IterMutInner::Empty => None,
            IterMutInner::BTree(it) => it.next_back(),
        }
    }
}

impl<'a> FusedIterator for IterMut<'a> {}

impl IntoIterator for Object {
    type Item = (Value, Value);
    type IntoIter = IntoIter;
    fn into_iter(mut self) -> Self::IntoIter {
        IntoIter {
            inner: match core::mem::take(&mut self.repr) {
                Repr::Empty => IntoIterInner::Empty,
                Repr::Frozen(v) => IntoIterInner::Frozen(Vec::from(v).into_iter()),
                Repr::BTree(m) => IntoIterInner::BTree(m.into_iter()),
            },
        }
    }
}

impl<'a> IntoIterator for &'a Object {
    type Item = (&'a Value, &'a Value);
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_sorted()
    }
}

impl<'a> IntoIterator for &'a mut Object {
    type Item = (&'a Value, &'a mut Value);
    type IntoIter = IterMut<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! See [`Array`].

mod iter;
mod serde;

use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;
use core::ops;

use crate::value::Value;
use vstd::prelude::{proof, verus_spec, verus_verify};

#[cfg(verus_keep_ghost)]
use crate::verify::value_cmp::{canon, canon_values, CanonView};
#[cfg(verus_keep_ghost)]
use crate::verify::value_specs::ValueView;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub use iter::{ArrayIntoIter, ArrayIter, ArrayIterMut};

/// Opaque, ordered sequence of [`Value`]s.
///
/// The current backing storage is `Vec<Value>`. The inner field is private so
/// the representation can change without touching call sites.
/// Serde serialization follows the callback nesting budget documented on [`Value`].
#[derive(Default, Clone)]
#[verus_verify]
#[verus_verify(accept_recursive_types)]
#[verus_verify(external_derive)]
pub struct Array {
    inner: Vec<Value>,
}

// Keep ghost definitions in this module for private-field access and unfolding.
#[cfg(verus_keep_ghost)]
include!("../../verify/array/mod_proofs.rs");
#[cfg(verus_keep_ghost)]
include!("../../verify/array/iter_proofs.rs");

#[verus_verify]
impl Array {
    /// Create an empty `Array`.
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == Seq::empty(),
    )]
    pub const fn new() -> Self {
        Self { inner: Vec::new() }
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result == self@.len(),
    )]
    pub const fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result == (self@.len() == 0),
    )]
    pub const fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            if index < self@.len() {
                result matches Some(value) && value@ == self@[index as int]
            } else {
                result is None
            },
    )]
    pub fn get(&self, index: usize) -> Option<&Value> {
        self.inner.get(index)
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            if index < old(self)@.len() {
                &&& result matches Some(value)
                &&& value@ == old(self)@[index as int]
                &&& final(self)@ == old(self)@.update(index as int, final(value)@)
            } else {
                &&& result is None
                &&& final(self)@ == old(self)@
            },
    )]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut Value> {
        // Avoid implicit DerefMut, which trips the pinned Verus trait checker.
        self.inner.as_mut_slice().get_mut(index)
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            if self@.len() == 0 {
                result is None
            } else {
                result matches Some(value) && value@ == self@[0]
            },
    )]
    pub fn first(&self) -> Option<&Value> {
        self.inner.first()
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            if self@.len() == 0 {
                result is None
            } else {
                result matches Some(value) && value@ == self@[self@.len() - 1]
            },
    )]
    pub fn last(&self) -> Option<&Value> {
        self.inner.last()
    }

    #[inline]
    pub fn contains(&self, value: &Value) -> bool {
        self.inner.contains(value)
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == self.elements(),
            result@.map(|i: int, value: Value| value@) == self@,
    )]
    pub const fn as_slice(&self) -> &[Value] {
        self.inner.as_slice()
    }

    /// Iteration in element order. Non-resumable.
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == self@,
            result.remaining().len() == self@.len(),
            forall|i: int| #![trigger result.remaining()[i]]
                0 <= i < self@.len() ==> result.remaining()[i]@ == self@[i],
            result.obeys_prophetic_iter_laws(),
            result.decrease() is Some,
            canon(ValueView::Array(self@)) == CanonView::Array(canon_values(result.remaining())),
    )]
    pub fn iter(&self) -> ArrayIter<'_> {
        proof! {
            assert forall|values: Seq<&Value>|
                values.len() == self@.len()
                    && (forall|i: int| 0 <= i < self@.len() ==> #[trigger] values[i]@ == self@[i])
                implies canon(ValueView::Array(self@))
                    == CanonView::Array(#[trigger] canon_values(values)) by {
                crate::verify::value_cmp::lemma_canon_array(self@, values);
            }
        }
        ArrayIter {
            inner: self.inner.iter(),
        }
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result.remaining().len() == old(self)@.len() == final(self)@.len(),
            forall|i: int| #![trigger result.remaining()[i]]
                0 <= i < old(self)@.len() ==>
                    result.remaining()[i]@ == old(self)@[i],
            forall|i: int| #![trigger result.remaining()[i]] #![trigger final(self)@[i]]
                0 <= i < old(self)@.len() ==>
                    final(result.remaining()[i])@ == final(self)@[i],
            result.obeys_prophetic_iter_laws(),
            result.produces().all(|produced: bool| produced),
            result.decrease() is Some,
    )]
    pub fn iter_mut(&mut self) -> ArrayIterMut<'_> {
        ArrayIterMut {
            inner: self.inner.as_mut_slice().iter_mut(),
        }
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            final(self)@ == old(self)@.push(value@),
    )]
    pub fn push(&mut self, value: Value) {
        self.inner.push(value);
    }

    #[inline]
    #[verus_spec(
        ensures
            final(self)@ == old(self)@ + old(other)@,
            final(other)@ == Seq::<crate::verify::value_specs::ValueView>::empty(),
    )]
    pub fn append(&mut self, other: &mut Array) {
        self.inner.append(&mut other.inner);
    }

    #[inline]
    #[verus_spec(
        ensures
            old(self)@.is_prefix_of(final(self)@),
            crate::verify::vec_assumptions::extend_ensures(
                old(self).elements(), final(self).elements(), iter,
            ),
    )]
    pub fn extend<I: IntoIterator<Item = Value>>(&mut self, iter: I) {
        self.inner.extend(iter);
    }

    /// Append all elements of `other` (by clone) to the end of `self`.
    #[inline]
    #[verus_spec(
        ensures
            final(self)@ == old(self)@ + other@.map(|i: int, value: Value| value@),
    )]
    pub fn extend_from_slice(&mut self, other: &[Value]) {
        self.inner.extend_from_slice(other);
    }

    #[inline]
    #[verus_spec(
        requires
            crate::verify::vec_assumptions::retain_requires(self.elements(), f),
        ensures
            final(self)@.len() <= old(self)@.len(),
            crate::verify::vec_assumptions::retain_ensures(
                old(self).elements(), final(self).elements(), f,
            ),
    )]
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&Value) -> bool,
    {
        self.inner.retain(f);
    }

    #[inline]
    #[verus_spec(
        ensures
            final(self)@ == Seq::<crate::verify::value_specs::ValueView>::empty(),
    )]
    pub fn clear(&mut self) {
        self.inner.clear();
    }

    #[inline]
    #[verus_spec(
        ensures
            final(self)@ == old(self)@.reverse(),
    )]
    // Preserve the existing non-const API while bypassing DerefMut.
    #[allow(clippy::missing_const_for_fn)]
    pub fn reverse(&mut self) {
        self.inner.as_mut_slice().reverse();
    }

    #[inline]
    #[verus_spec(
        ensures
            final(self)@.len() == old(self)@.len(),
            final(self).elements().to_multiset() == old(self).elements().to_multiset(),
            final(self)@.to_multiset() == old(self)@.to_multiset(),
            forall|i: int, j: int| #![trigger final(self)@[i], final(self)@[j]]
                0 <= i < j < final(self)@.len() ==> crate::verify::value_cmp::value_cmp(
                    final(self)@[i], final(self)@[j],
                ) != Ordering::Greater,
    )]
    pub fn sort(&mut self) {
        proof! {
            crate::verify::value_cmp::lemma_value_obeys_cmp();
        }
        self.inner.as_mut_slice().sort();
        proof! {
            lemma_array_view_map_values(*old(self));
            lemma_array_view_map_values(*self);
            lemma_map_values_to_multiset(
                old(self).elements(),
                self.elements(),
                |v: Value| crate::verify::value_specs::value_view(v),
            );
        }
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result@.map(|i: int, value: Value| value@) == self@,
    )]
    pub fn to_vec(&self) -> Vec<Value> {
        self.inner.clone()
    }

    #[inline]
    #[verus_spec(result =>
        ensures
            result@.map(|i: int, value: Value| value@) == self@,
    )]
    pub fn into_vec(mut self) -> Vec<Value> {
        core::mem::take(&mut self.inner)
    }

    /// Wrap into a `Value::Array`.
    #[inline]
    #[verus_spec(result =>
        ensures
            result == Value::Array(crate::Rc::new(self)),
            result@ == crate::verify::value_specs::ValueView::Array(self@),
    )]
    pub fn into_value(self) -> Value {
        Value::Array(crate::Rc::new(self))
    }

    /// Create a resumable cursor over elements in order. O(1).
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == 0,
    )]
    pub const fn cursor(&self) -> ArrayCursor {
        ArrayCursor { index: 0 }
    }

    /// Advance `cursor` and yield the next element.
    #[verus_spec(result =>
        ensures
            if old(cursor)@ < self@.len() {
                &&& result matches Some(value)
                &&& value@ == self@[old(cursor)@ as int]
                &&& final(cursor)@ == old(cursor)@ + 1
            } else {
                &&& result is None
                &&& final(cursor)@ == old(cursor)@
            },
    )]
    pub fn next<'a>(&'a self, cursor: &mut ArrayCursor) -> Option<&'a Value> {
        proof! {
            vstd::std_specs::vec::axiom_spec_len(&self.inner);
        }
        let value = self.inner.get(cursor.index)?;
        cursor.index = cursor.index.saturating_add(1);
        Some(value)
    }
}

impl Drop for Array {
    fn drop(&mut self) {
        if !self.inner.is_empty() {
            super::release_values(super::ReleaseFrame::Array(
                core::mem::take(self).into_iter(),
            ));
        }
    }
}

/// Opaque resumable cursor over an [`Array`]'s elements.
#[derive(Debug, Clone)]
#[verus_verify]
pub struct ArrayCursor {
    index: usize,
}

impl Ord for Array {
    fn cmp(&self, other: &Self) -> Ordering {
        super::compare_values(super::CompareFrame::Array(self.iter(), other.iter()), None)
    }
}

impl PartialEq for Array {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self, other)
            || (self.len() == other.len()
                && super::compare_values(
                    super::CompareFrame::Array(self.iter(), other.iter()),
                    Some(true),
                )
                .is_eq())
    }
}

impl Eq for Array {}

impl PartialOrd for Array {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Array {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        super::debug_values(super::DebugFrame::Array(self.iter(), true), f)
    }
}

impl Extend<Value> for Array {
    fn extend<I: IntoIterator<Item = Value>>(&mut self, iter: I) {
        self.inner.extend(iter);
    }
}

impl FromIterator<Value> for Array {
    fn from_iter<I: IntoIterator<Item = Value>>(iter: I) -> Self {
        Self {
            inner: Vec::from_iter(iter),
        }
    }
}

#[verus_verify]
impl From<Vec<Value>> for Array {
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == values@.map(|i: int, value: Value| value@),
    )]
    fn from(values: Vec<Value>) -> Self {
        Self { inner: values }
    }
}

impl ops::Index<usize> for Array {
    type Output = Value;

    /// Indexes the array. Returns `&Value::Undefined` for out-of-range
    /// indices rather than panicking, matching `Value`'s indexing semantics.
    /// Use [`Array::get`] to distinguish "missing" from "present-and-Undefined".
    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        self.inner.get(index).unwrap_or(&Value::Undefined)
    }
}

#[verus_verify]
impl From<Array> for Value {
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Array(a@),
    )]
    fn from(a: Array) -> Self {
        a.into_value()
    }
}

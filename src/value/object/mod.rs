// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! See [`Object`].
//!
//! `Object` uses private storage variants tuned for memory and mutation cost.
//! `Frozen` means compact boxed-slice storage, not semantic immutability:
//! mutable APIs such as [`Object::insert`], [`Object::remove`], and
//! [`Object::get_mut`] may update values in place or thaw storage
//! transparently. `Empty`, `Frozen`, and `BTree` are optimization
//! details and callers must not depend on which representation is selected.
//!
//! The implementation is split across sibling modules that share the private
//! `repr` field: [`mutate`] (insert/remove/retain/get_or_insert_with),
//! [`freeze`] (freeze/thaw transitions), and [`cursor`] (resumable iteration).

mod cursor;
mod freeze;
#[cfg(verus_keep_ghost)]
mod freeze_assumptions;
mod iter;
mod mutate;
mod serde;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use core::cmp::Ordering;
use core::fmt;

use crate::value::Value;
use vstd::prelude::{verus_spec, verus_verify};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(feature = "rvm")]
pub use cursor::ObjectCursor;
pub use iter::{IntoIter, Iter, IterMut};

/// Opaque, ordered key-value map keyed by [`Value`].
///
/// Backed by a three-variant representation: empty objects use zero-allocation
/// storage, mutable objects use `BTreeMap`, and read-mostly objects freeze to an
/// exact-size boxed slice. The representation is private so it can change
/// without touching call sites.
/// Serde serialization follows the callback nesting budget documented on [`Value`].
///
/// # Iteration
///
/// - [`Object::iter`] — implementation-defined order; non-resumable.
/// - [`Object::iter_sorted`] — sorted by `Value::Ord`; non-resumable.
/// - [`Object::cursor`] / [`Object::next`] — implementation-defined order,
///   resumable; cheapest per-step cost. Used by interpreter/RVM when iteration
///   must yield mid-flight.
#[derive(Default, Clone)]
#[verus_verify]
#[verus_verify(accept_recursive_types)]
#[verus_verify(external_derive)]
pub struct Object {
    pub(super) repr: Repr,
}

#[derive(Clone)]
#[verus_verify]
#[verus_verify(accept_recursive_types)]
#[verus_verify(external_derive)]
pub(super) enum Repr {
    Empty,
    /// Compact sorted, deduplicated entries with no spare capacity.
    ///
    /// Release-critical invariant: Frozen keys are strictly sorted and deduplicated.
    /// `get`/`insert`/cursor resume use binary search in all builds, so every construction
    /// path must preserve this before entering `Repr::Frozen`.
    Frozen(Box<[(Value, Value)]>),
    BTree(BTreeMap<Value, Value>),
}

#[cfg(verus_keep_ghost)]
verus! {

// Naming the tuple exposes the field projection to Verus's height axiom.
proof fn lemma_entry_key_decreases(entry: (Value, Value))
    ensures
        is_smaller_than(entry.0, entry),
{
}

impl Object {
    pub(crate) closed spec fn deep_view(&self) -> crate::verify::value_specs::ObjectView
        decreases *self,
    {
        decreases_by(Self::deep_view_decreases);

        match &self.repr {
            Repr::Empty => vstd::set::Set::empty(),
            Repr::Frozen(entries) => entries@.to_set().map(
                |entry: (Value, Value)| if entries@.contains(entry) {
                    (
                        crate::verify::value_specs::value_view(entry.0),
                        crate::verify::value_specs::value_view(entry.1),
                    )
                } else {
                    arbitrary()
                },
            ),
            Repr::BTree(entries) => entries@.dom().map(
                |key: Value| if entries@.dom().contains(key) {
                    (
                        crate::verify::value_specs::value_view(key),
                        crate::verify::value_specs::value_view(entries@[key]),
                    )
                } else {
                    arbitrary()
                },
            ),
        }
    }

    #[verifier::decreases_by]
    proof fn deep_view_decreases(&self) {
        if let Repr::BTree(entries) = &self.repr {
            assert forall|key: Value| entries@.dom().contains(key) implies
                #[trigger] is_smaller_than(key, *self) by {
                vstd::map::axiom_map_decreases_to_entry(entries@, key);
                lemma_entry_key_decreases((key, entries@[key]));
            }
        }
    }
}

impl View for Object {
    type V = crate::verify::value_specs::ObjectView;

    open(crate) spec fn view(&self) -> Self::V {
        self.deep_view()
    }
}

} // verus!

impl Default for Repr {
    #[inline]
    fn default() -> Self {
        Repr::Empty
    }
}

impl Drop for Object {
    fn drop(&mut self) {
        if !self.is_empty() {
            super::release_values(super::ReleaseFrame::Object(
                core::mem::take(self).into_iter(),
            ));
        }
    }
}

#[verus_verify]
impl Object {
    /// Create an empty `Object`.
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == vstd::set::Set::empty(),
    )]
    pub const fn new() -> Self {
        Self { repr: Repr::Empty }
    }
}

impl Object {
    #[inline]
    pub fn len(&self) -> usize {
        match &self.repr {
            Repr::Empty => 0,
            Repr::Frozen(v) => v.len(),
            Repr::BTree(m) => m.len(),
        }
    }

    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == (self@.len() == 0),
    )]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, key: &Value) -> Option<&Value> {
        match &self.repr {
            Repr::Empty => None,
            Repr::Frozen(v) => match v.binary_search_by(|(k, _)| k.cmp(key)) {
                Ok(i) => Some(&v[i].1),
                Err(_) => None,
            },
            Repr::BTree(m) => m.get(key),
        }
    }

    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == crate::verify::value_specs::object_value(self@, key@).is_some(),
    )]
    pub fn contains_key(&self, key: &Value) -> bool {
        self.get(key).is_some()
    }

    pub fn get_mut(&mut self, key: &Value) -> Option<&mut Value> {
        // Returning `&mut Value` for an existing key is a value-only mutation:
        // it never reorders or removes keys, so `Frozen` storage is preserved
        // in place rather than thawed (mirrors `insert`/`get_or_insert_with`).
        match &mut self.repr {
            Repr::Empty => None,
            Repr::Frozen(v) => match v.binary_search_by(|(k, _)| k.cmp(key)) {
                Ok(i) => Some(&mut v[i].1),
                Err(_) => None,
            },
            Repr::BTree(m) => m.get_mut(key),
        }
    }

    /// Iteration in implementation-defined order. Non-resumable.
    ///
    /// For both current backends this happens to be sorted by `Value::Ord`,
    /// but callers MUST NOT depend on that. Use [`Object::iter_sorted`] when
    /// deterministic order is required, or [`Object::cursor`] when iteration
    /// must yield and resume.
    pub fn iter(&self) -> impl Iterator<Item = (&Value, &Value)> + '_ {
        self.iter_sorted()
    }

    /// Iteration in sorted key order (by `Value::Ord`). Non-resumable.
    ///
    /// Use this for serialization, snapshots, hashing, `Debug`, the
    /// `object.keys` builtin, etc.
    #[inline]
    pub fn iter_sorted(&self) -> Iter<'_> {
        Iter {
            inner: match &self.repr {
                Repr::Empty => iter::IterInner::Empty,
                Repr::Frozen(v) => iter::IterInner::Frozen(v.iter()),
                Repr::BTree(m) => iter::IterInner::BTree(m.iter()),
            },
        }
    }

    pub fn keys(&self) -> impl Iterator<Item = &Value> + '_ {
        self.iter_sorted().map(|(k, _)| k)
    }

    pub fn keys_sorted(&self) -> impl Iterator<Item = &Value> + '_ {
        self.iter_sorted().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl Iterator<Item = &Value> + '_ {
        self.iter_sorted().map(|(_, v)| v)
    }

    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_> {
        // Frozen storage is read-only, so thaw it in place before handing out
        // mutable element references. After this, repr is never Frozen.
        self.thaw();
        IterMut {
            inner: match &mut self.repr {
                // `thaw` above guarantees repr is not Frozen here; the Frozen
                // arm is dead, but yielding an empty iterator keeps the match
                // total without a panic.
                Repr::Empty | Repr::Frozen(_) => iter::IterMutInner::Empty,
                Repr::BTree(m) => iter::IterMutInner::BTree(m.iter_mut()),
            },
        }
    }
}

// ---- Hand-written PartialEq/Eq/Ord -------------------------------------
//
// Defined in terms of `iter_sorted()` so equality and ordering are
// consistent with the canonical (sorted) view of the entries and are
// therefore independent of the storage variant. A derived PartialEq on
// `Repr` would incorrectly distinguish `Frozen` from `BTree` even when they
// hold identical entries.

impl PartialEq for Object {
    fn eq(&self, other: &Self) -> bool {
        if core::ptr::eq(self, other) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        super::compare_values(
            super::CompareFrame::Object(self.iter_sorted(), other.iter_sorted()),
            Some(true),
        )
        .is_eq()
    }
}

impl Eq for Object {}

impl Ord for Object {
    fn cmp(&self, other: &Self) -> Ordering {
        super::compare_values(
            super::CompareFrame::Object(self.iter_sorted(), other.iter_sorted()),
            None,
        )
    }
}

impl PartialOrd for Object {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Object {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        super::debug_values(super::DebugFrame::Object(self.iter_sorted(), true), f)
    }
}

impl Extend<(Value, Value)> for Object {
    fn extend<I: IntoIterator<Item = (Value, Value)>>(&mut self, iter: I) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }
}

impl FromIterator<(Value, Value)> for Object {
    fn from_iter<I: IntoIterator<Item = (Value, Value)>>(iter: I) -> Self {
        let mut o = Object::new();
        for (k, v) in iter {
            o.insert(k, v);
        }
        o
    }
}

impl From<BTreeMap<Value, Value>> for Object {
    fn from(map: BTreeMap<Value, Value>) -> Self {
        if map.is_empty() {
            Self { repr: Repr::Empty }
        } else {
            Self {
                repr: Repr::BTree(map),
            }
        }
    }
}

impl From<Object> for Value {
    #[inline]
    fn from(o: Object) -> Self {
        o.into_value()
    }
}

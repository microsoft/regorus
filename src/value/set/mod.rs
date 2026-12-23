// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! See [`Set`].

mod iter;
mod serde;

use alloc::collections::BTreeSet;
use core::cmp::Ordering;
use core::fmt;
use core::ops::Bound;

use crate::value::Value;
use vstd::prelude::{proof, verus_spec, verus_verify};

#[cfg(verus_keep_ghost)]
use crate::verify::value_cmp::*;
#[cfg(verus_keep_ghost)]
use crate::verify::value_specs::{set_contains, set_get, values_equal, ValueView};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[allow(unused_imports)] // surface for downstream PRs
pub use iter::{IntoIter, Iter};

/// Opaque, ordered set of [`Value`]s.
///
/// The current backing storage is `BTreeSet<Value>`. The inner field is
/// private so the representation can change (hash-backed, lazy, bloom-fronted,
/// FFI-backed) without touching call sites.
/// Serde serialization follows the callback nesting budget documented on [`Value`].
///
/// # Iteration
///
/// - [`Set::iter`] — implementation-defined order; non-resumable.
/// - [`Set::iter_sorted`] — sorted by `Value::Ord`; non-resumable.
/// - [`Set::cursor`] / [`Set::next`] — implementation-defined order,
///   resumable; cheapest per-step cost. Used by interpreter/RVM when iteration
///   must yield mid-flight.
#[derive(Default, Clone)]
#[verus_verify]
#[verus_verify(accept_recursive_types)]
#[verus_verify(external_derive)]
pub struct Set {
    inner: BTreeSet<Value>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Set {
    // Unverified constructors and mutations are trusted to preserve this storage invariant.
    // It is `btree_set_inv` with `cmp_spec` unfolded, plus `value_btree_key_laws`, to avoid
    // depending on `Value: Ord`.
    #[verifier::type_invariant]
    pub(crate) closed spec fn inv(&self) -> bool {
        &&& value_btree_key_laws()
        &&& vstd::std_specs::btree::btree_set_wf(&self.inner)
        &&& forall|k1: Value, k2: Value|
            {
                &&& #[trigger] self.inner@.contains(k1)
                &&& #[trigger] self.inner@.contains(k2)
                &&& k1 != k2
            } ==> value_cmp(k1@, k2@) != Ordering::Equal
    }

    pub(crate) closed spec fn deep_view(&self) -> crate::verify::value_specs::SetView
        decreases *self,
    {
        self.inner@.map(
            |value: Value| if self.inner@.contains(value) {
                crate::verify::value_specs::value_view(value)
            } else {
                arbitrary()
            },
        )
    }

    proof fn lemma_len(&self)
        requires
            self.inv(),
        ensures
            self@.len() == self.inner@.len(),
            (canon(ValueView::Set(self@))->Set_0).len() == self@.len(),
    {
        let source = self.inner@;
        let view = |value: Value| if source.contains(value) { value@ } else { arbitrary() };
        let key = |value: ValueView| canon(value);
        assert(source.injective_on(|value: Value| key(view(value)))) by {
            assert forall|a: Value, b: Value|
                source.contains(a) && source.contains(b)
                    && #[trigger] key(view(a)) == #[trigger] key(view(b)) implies a == b by {
                lemma_canon_cmp_refl(canon(a@));
            }
        }
        lemma_injective_map(source, view, key);
        assert(self@ == source.map(view));
        lemma_canon_set_len(self@);
    }

    // BTree lookups find a stored key that `cmp`s `Equal`, while the model looks values up
    // with `values_equal`. The two agree, and the storage invariant leaves at most one match.
    proof fn lemma_lookup(&self, value: ValueView)
        requires
            self.inv(),
        ensures
            set_contains(self@, value) <==> exists|key: Value|
                #[trigger] self.inner@.contains(key) && value_cmp(value, key@) == Ordering::Equal,
            forall|key: Value|
                #[trigger] self.inner@.contains(key) && value_cmp(value, key@) == Ordering::Equal
                    ==> set_get(self@, value) == Some(key@),
    {
        broadcast use vstd::set::Set::lemma_map_contains;

        assert forall|key: Value| #[trigger] self.inner@.contains(key) implies {
            &&& self@.contains(key@)
            &&& values_equal(key@, value) <==> value_cmp(value, key@) == Ordering::Equal
        } by {
            lemma_values_equal_cmp(key@, value);
        }
        assert forall|stored: ValueView| #[trigger] self@.contains(stored) implies
            exists|key: Value| #[trigger] self.inner@.contains(key) && key@ == stored by {}
        if exists|key: Value|
            #[trigger] self.inner@.contains(key) && value_cmp(value, key@) == Ordering::Equal {
            let key = choose|key: Value|
                #[trigger] self.inner@.contains(key) && value_cmp(value, key@) == Ordering::Equal;
            assert(self@.contains(key@) && values_equal(key@, value));
        }
        if set_contains(self@, value) {
            let stored = choose|stored: ValueView|
                #[trigger] self@.contains(stored) && values_equal(stored, value);
            let key = choose|key: Value| #[trigger] self.inner@.contains(key) && key@ == stored;
            assert(value_cmp(value, key@) == Ordering::Equal);
        }
        assert forall|key: Value|
            #[trigger] self.inner@.contains(key) && value_cmp(value, key@) == Ordering::Equal
                implies set_get(self@, value) == Some(key@) by {
            assert(self@.contains(key@) && values_equal(key@, value));
            let stored = choose|stored: ValueView|
                #[trigger] self@.contains(stored) && values_equal(stored, value);
            let other = choose|other: Value|
                #[trigger] self.inner@.contains(other) && other@ == stored;
            lemma_canon_cmp_equal(canon(value), canon(key@));
            lemma_canon_cmp_equal(canon(value), canon(other@));
            lemma_canon_cmp_refl(canon(other@));
            assert(other == key);
        }
    }

    proof fn lemma_sorted_enumerations(&self)
        requires
            self.inv(),
        ensures
            forall|values: Seq<&Value>|
                #![trigger canon_values(values)]
                #![trigger vstd::std_specs::btree::increasing_seq(values)]
                values.unref().to_set() == self.inner@
                    && vstd::std_specs::btree::increasing_seq(values) ==>
                    canon(ValueView::Set(self@)) == CanonView::Set(canon_values(values))
                        && values.len() == self@.len(),
    {
        reveal(canon_values);
        assert forall|values: Seq<&Value>|
            #![trigger canon_values(values)]
            #![trigger vstd::std_specs::btree::increasing_seq(values)]
            values.unref().to_set() == self.inner@
                && vstd::std_specs::btree::increasing_seq(values) implies
                canon(ValueView::Set(self@)) == CanonView::Set(canon_values(values))
                    && values.len() == self@.len() by {
            assert(canon_sorted(canon_values(values))) by {
                reveal(canon_sorted);
                assert forall|i: int, j: int| 0 <= i < j < values.len() implies
                    canon_cmp(#[trigger] canon_values(values)[i], #[trigger] canon_values(values)[j])
                        == Ordering::Less by {
                    assert(value_cmp(values[i]@, values[j]@) == Ordering::Less);
                }
            }
            let views = values.map_values(|value: &Value| value@);
            assert(views.to_set() =~= self@) by {
                assert forall|view: ValueView|
                    #[trigger] views.to_set().contains(view) <==> self@.contains(view) by {
                    if views.to_set().contains(view) {
                        let i = choose|i: int| 0 <= i < views.len() && views[i] == view;
                        assert(values.unref()[i] == *values[i]);
                        assert(self.inner@.contains(*values[i]));
                    }
                    if self@.contains(view) {
                        let value = choose|value: Value|
                            self.inner@.contains(value) && value@ == view;
                        let i = choose|i: int|
                            0 <= i < values.len() && values.unref()[i] == value;
                        assert(views[i] == view);
                    }
                }
            }
            lemma_canon_set(self@, values);
        }
    }
}

impl View for Set {
    type V = crate::verify::value_specs::SetView;

    open(crate) spec fn view(&self) -> Self::V {
        self.deep_view()
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for Iter<'a> {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&self.inner)
    }

    closed spec fn remaining(&self) -> Seq<Self::Item> {
        vstd::std_specs::iter::IteratorSpec::remaining(&self.inner)
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        vstd::std_specs::iter::IteratorSpec::produces(&self.inner)
    }

    closed spec fn decrease(&self) -> Option<nat> {
        vstd::std_specs::iter::IteratorSpec::decrease(&self.inner)
    }

    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        vstd::std_specs::iter::IteratorSpec::peek(&self.inner, index)
    }
}

} // verus!

impl Drop for Set {
    fn drop(&mut self) {
        if !self.inner.is_empty() {
            super::release_values(super::ReleaseFrame::Set(core::mem::take(self).into_iter()));
        }
    }
}

#[verus_verify]
impl Set {
    /// Create an empty `Set`.
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == vstd::set::Set::empty(),
    )]
    pub const fn new() -> Self {
        proof! {
            lemma_value_btree_key_laws();
        }
        Self {
            inner: BTreeSet::new(),
        }
    }
}

impl Set {
    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == self@.len(),
            (canon(ValueView::Set(self@))->Set_0).len() == result,
    )]
    pub fn len(&self) -> usize {
        proof! {
            use_type_invariant(self);
            self.lemma_len();
            vstd::std_specs::btree::axiom_spec_btree_set_len(&self.inner);
        }
        self.inner.len()
    }

    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == (self@.len() == 0),
    )]
    pub fn is_empty(&self) -> bool {
        proof! {
            use_type_invariant(self);
            self.lemma_len();
            vstd::set_lib::lemma_set_empty_equivalency_len(self.inner@);
        }
        self.inner.is_empty()
    }

    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == set_contains(self@, value@),
    )]
    pub fn contains(&self, value: &Value) -> bool {
        proof! {
            use_type_invariant(self);
            self.lemma_lookup(value@);
            lemma_value_obeys_cmp();
            broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
            assert(vstd::std_specs::btree::btree_set_inv(&self.inner));
        }
        self.inner.contains(value)
    }

    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            match set_get(self@, value@) {
                Some(found) => {
                    &&& result matches Some(stored)
                    &&& stored@ == found
                },
                None => result is None,
            },
    )]
    pub fn get(&self, value: &Value) -> Option<&Value> {
        proof! {
            use_type_invariant(self);
            self.lemma_lookup(value@);
            lemma_value_obeys_cmp();
            broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
            assert(vstd::std_specs::btree::btree_set_inv(&self.inner));
        }
        self.inner.get(value)
    }

    /// First element in sorted order (by `Value::Ord`).
    #[inline]
    pub fn first(&self) -> Option<&Value> {
        self.iter_sorted().next()
    }

    /// Last element in sorted order (by `Value::Ord`).
    #[inline]
    pub fn last(&self) -> Option<&Value> {
        self.iter_sorted().next_back()
    }

    /// Iteration in implementation-defined order. Non-resumable.
    ///
    /// For the current BTree-backed storage this happens to be sorted, but
    /// callers MUST NOT depend on that. Use [`Set::iter_sorted`] when
    /// deterministic order is required, or [`Set::cursor`] when iteration
    /// must yield and resume.
    #[inline]
    pub fn iter(&self) -> Iter<'_> {
        Iter {
            inner: self.inner.iter(),
        }
    }

    /// Iteration in sorted order (by `Value::Ord`). Non-resumable.
    ///
    /// Use this for serialization, snapshots, hashing, `Debug`, etc.
    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result.obeys_prophetic_iter_laws(),
            result.decrease() is Some,
            result.remaining().len() == self@.len(),
            canon(ValueView::Set(self@)) == CanonView::Set(canon_values(result.remaining())),
    )]
    pub fn iter_sorted(&self) -> Iter<'_> {
        proof! {
            use_type_invariant(self);
            self.lemma_sorted_enumerations();
            self.lemma_len();
        }
        // BTree backend iterates sorted natively.
        Iter {
            inner: self.inner.iter(),
        }
    }

    /// Insert `value`. Returns `true` if the value was newly inserted.
    #[inline]
    pub fn insert(&mut self, value: Value) -> bool {
        self.inner.insert(value)
    }

    #[inline]
    pub fn remove(&mut self, value: &Value) -> bool {
        self.inner.remove(value)
    }

    #[inline]
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&Value) -> bool,
    {
        self.inner.retain(f);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.inner.clear();
    }

    #[inline]
    pub fn append(&mut self, other: &mut Set) {
        self.inner.append(&mut other.inner);
    }

    /// Set intersection. Returns a new `Set` containing the elements
    /// present in both `self` and `other`.
    pub fn intersection(&self, other: &Set) -> Set {
        Set {
            inner: self.inner.intersection(&other.inner).cloned().collect(),
        }
    }

    /// Set union. Returns a new `Set` containing the elements present in
    /// either `self` or `other`.
    pub fn union(&self, other: &Set) -> Set {
        Set {
            inner: self.inner.union(&other.inner).cloned().collect(),
        }
    }

    /// Set difference. Returns a new `Set` containing the elements present
    /// in `self` but not in `other`.
    pub fn difference(&self, other: &Set) -> Set {
        Set {
            inner: self.inner.difference(&other.inner).cloned().collect(),
        }
    }

    #[inline]
    pub fn is_subset(&self, other: &Set) -> bool {
        self.inner.is_subset(&other.inner)
    }

    /// Wrap into a `Value::Set`.
    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == Value::Set(crate::Rc::new(self)),
            result@ == crate::verify::value_specs::ValueView::Set(self@),
    )]
    pub fn into_value(self) -> Value {
        Value::Set(crate::Rc::new(self))
    }

    /// Create a resumable cursor over elements in implementation-defined
    /// order. Stable for the lifetime of `&self`. O(1).
    ///
    /// The cursor is fully self-owned (it stores a clone of the last-seen
    /// element, not a reference) so it can be stored as a field of a
    /// long-lived state struct — e.g. an RVM iteration frame that persists
    /// across instruction dispatches. As a consequence, mutating the `Set`
    /// between `next()` calls is not rejected by the borrow checker; the
    /// resulting iteration order in that case is unspecified.
    #[inline]
    pub const fn cursor(&self) -> SetCursor {
        SetCursor {
            inner: SetCursorInner::BTree(None),
        }
    }

    /// Advance `cursor` and yield the next element. O(log n) for the BTree
    /// backend (range probe); future hash/inline variants may be O(1).
    pub fn next<'a>(&'a self, cursor: &mut SetCursor) -> Option<&'a Value> {
        let SetCursorInner::BTree(ref mut last) = cursor.inner;
        let next = last.as_ref().map_or_else(
            || self.inner.iter().next(),
            |prev| {
                // `(Bound<&T>, Bound<&T>)` impls `RangeBounds<T>` — no clone
                // needed to build the resume bound.
                self.inner
                    .range((Bound::Excluded(prev), Bound::Unbounded))
                    .next()
            },
        );
        let v = next?;
        *last = Some(v.clone());
        Some(v)
    }
}

/// Opaque resumable cursor over a [`Set`]'s elements in
/// implementation-defined order.
///
/// Self-owned: holds no borrow on the `Set`, so it can be stored as a
/// field of a long-lived state struct (e.g. an RVM iteration frame).
#[derive(Debug, Clone)]
pub struct SetCursor {
    inner: SetCursorInner,
}

#[derive(Debug, Clone)]
enum SetCursorInner {
    /// BTree backend cursor: tracks last-seen element. `None` means "before start".
    BTree(Option<Value>),
}

// ---- Hand-written Ord/PartialOrd ----------------------------------------
//
// Implemented in terms of `iter_sorted()` so ordering is consistent with the
// canonical (sorted) view of the elements and is therefore independent of
// the storage variant.

impl Ord for Set {
    fn cmp(&self, other: &Self) -> Ordering {
        super::compare_values(
            super::CompareFrame::Set(self.iter_sorted(), other.iter_sorted()),
            None,
        )
    }
}

impl PartialEq for Set {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self, other)
            || (self.len() == other.len()
                && super::compare_values(
                    super::CompareFrame::Set(self.iter_sorted(), other.iter_sorted()),
                    Some(true),
                )
                .is_eq())
    }
}

impl Eq for Set {}

impl PartialOrd for Set {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Set {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        super::debug_values(super::DebugFrame::Set(self.iter_sorted(), true), f)
    }
}

impl Extend<Value> for Set {
    fn extend<I: IntoIterator<Item = Value>>(&mut self, iter: I) {
        self.inner.extend(iter);
    }
}

impl FromIterator<Value> for Set {
    fn from_iter<I: IntoIterator<Item = Value>>(iter: I) -> Self {
        Self {
            inner: BTreeSet::from_iter(iter),
        }
    }
}

impl From<BTreeSet<Value>> for Set {
    #[inline]
    fn from(set: BTreeSet<Value>) -> Self {
        Self { inner: set }
    }
}

#[verus_verify]
impl From<Set> for Value {
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Set(s@),
    )]
    fn from(s: Set) -> Self {
        s.into_value()
    }
}

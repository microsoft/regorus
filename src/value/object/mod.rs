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
use vstd::prelude::{proof, verus_spec, verus_verify};

#[cfg(verus_keep_ghost)]
use crate::verify::value_cmp::*;
#[cfg(verus_keep_ghost)]
use crate::verify::value_specs::ValueView;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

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

pub(crate) open spec fn entry_refs<'a>() -> spec_fn(&'a (Value, Value)) -> (&'a Value, &'a Value) {
    |entry: &'a (Value, Value)| (&entry.0, &entry.1)
}

impl Object {
    // Freeze/thaw and unverified mutations are trusted to preserve key order and uniqueness.
    // The `BTree` case is `btree_map_inv` with `cmp_spec` unfolded, plus `value_btree_key_laws`,
    // to avoid depending on `Value: Ord`.
    #[verifier::type_invariant]
    pub(crate) closed spec fn inv(&self) -> bool {
        match &self.repr {
            Repr::Empty => true,
            Repr::Frozen(entries) => forall|i: int, j: int|
                #![trigger entries@[i], entries@[j]]
                0 <= i < j < entries@.len() ==>
                    crate::verify::value_cmp::value_cmp(entries@[i].0@, entries@[j].0@)
                        == Ordering::Less,
            Repr::BTree(entries) => {
                &&& value_btree_key_laws()
                &&& vstd::std_specs::btree::btree_map_wf(entries)
                &&& forall|k1: Value, k2: Value|
                    {
                        &&& #[trigger] entries@.contains_key(k1)
                        &&& #[trigger] entries@.contains_key(k2)
                        &&& k1 != k2
                    } ==> value_cmp(k1@, k2@) != Ordering::Equal
            },
        }
    }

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

    proof fn lemma_frozen_enumeration(&self, values: Seq<&(Value, Value)>)
        requires
            self.inv(),
            match &self.repr {
                Repr::Frozen(entries) => values.unref() == entries@,
                _ => false,
            },
        ensures
            canon(ValueView::Object(self@)) == CanonView::Object(
                canon_entries(values.map_values(entry_refs())),
            ),
            values.len() == self@.len(),
    {
        reveal(canon_entries);
        if let Repr::Frozen(entries) = &self.repr {
        let refs = values.map_values(entry_refs());
        let view = |entry: (Value, Value)| (entry.0@, entry.1@);
        let views = refs.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@));
        assert(self@ =~= entries@.to_set().map(view));
        entries@.lemma_to_set_map_commutes(view);
        assert(views =~= entries@.map_values(view));
        assert(canon_sorted(canon_entries(refs))) by {
            reveal(canon_sorted);
            assert forall|i: int, j: int| 0 <= i < j < refs.len() implies
                canon_cmp(#[trigger] canon_entries(refs)[i],
                    #[trigger] canon_entries(refs)[j]) == Ordering::Less by {
                assert(*values[i] == entries@[i] && *values[j] == entries@[j]);
                lemma_canon_entry_cmp(
                    canon(refs[i].0@), canon(refs[i].1@),
                    canon(refs[j].0@), canon(refs[j].1@),
                );
            }
        }
        lemma_canon_object(self@, refs);
        }
    }

    proof fn lemma_btree_enumeration(&self, values: Seq<(&Value, &Value)>)
        requires
            self.inv(),
            match &self.repr {
                Repr::BTree(entries) => values.unref().to_set() == entries@.kv_pairs(),
                _ => false,
            },
            vstd::std_specs::btree::increasing_seq(
                values.map_values(|entry: (&Value, &Value)| *entry.0),
            ),
        ensures
            canon(ValueView::Object(self@)) == CanonView::Object(canon_entries(values)),
            values.len() == self@.len(),
    {
        reveal(canon_entries);
        if let Repr::BTree(entries) = &self.repr {
        let view = |entry: (Value, Value)| (entry.0@, entry.1@);
        let views = values.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@));
        let source = entries@.dom();
        let key_view = |key: Value| if source.contains(key) {
            (key@, entries@[key]@)
        } else {
            arbitrary()
        };
        assert(self@ =~= source.map(key_view));
        let pairs = entries@.kv_pairs();
        assert(self@ =~= pairs.map(view)) by {
            assert forall|entry: (ValueView, ValueView)|
                #[trigger] self@.contains(entry) <==> pairs.map(view).contains(entry) by {
                if self@.contains(entry) {
                    let key = choose|key: Value|
                        #[trigger] source.contains(key) && key_view(key) == entry;
                    let pair = (key, entries@[key]);
                    assert(pairs.contains(pair));
                    assert(view(pair) == entry);
                }
                if pairs.map(view).contains(entry) {
                    let pair = choose|pair: (Value, Value)|
                        #[trigger] pairs.contains(pair) && view(pair) == entry;
                    assert(source.contains(pair.0));
                    assert(entries@[pair.0] == pair.1);
                    assert(key_view(pair.0) == entry);
                }
            }
        }
        values.unref().lemma_to_set_map_commutes(view);
        assert(views =~= values.unref().map_values(view));
        let keys = values.map_values(|entry: (&Value, &Value)| *entry.0);
        assert(canon_sorted(canon_entries(values))) by {
            reveal(canon_sorted);
            assert forall|i: int, j: int| 0 <= i < j < values.len() implies
                canon_cmp(#[trigger] canon_entries(values)[i],
                    #[trigger] canon_entries(values)[j]) == Ordering::Less by {
                assert(value_cmp(keys[i]@, keys[j]@) == Ordering::Less);
                lemma_canon_entry_cmp(
                    canon(values[i].0@), canon(values[i].1@),
                    canon(values[j].0@), canon(values[j].1@),
                );
            }
        }
        lemma_canon_object(self@, values);
        }
    }

    proof fn lemma_len(&self)
        requires
            self.inv(),
        ensures
            self@.len() == match &self.repr {
                Repr::Empty => 0,
                Repr::Frozen(entries) => entries@.len(),
                Repr::BTree(entries) => entries@.dom().len(),
            },
            (canon(ValueView::Object(self@))->Object_0).len() == self@.len(),
    {
        match &self.repr {
            Repr::Empty => {
                assert(self@ =~= vstd::set::Set::empty());
                let empty = Seq::<(&Value, &Value)>::empty();
                lemma_canon_entries(empty);
                assert(empty.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@)).to_set()
                    =~= self@);
                assert(canon_entries(empty) =~= Seq::empty());
                assert(canon_sorted(canon_entries(empty))) by {
                    reveal(canon_sorted);
                }
                lemma_canon_object(self@, empty);
            },
            Repr::Frozen(entries) => {
                assert(entries@.as_ref().unref() =~= entries@);
                self.lemma_frozen_enumeration(entries@.as_ref());
                lemma_canon_entries(entries@.as_ref().map_values(entry_refs()));
            },
            Repr::BTree(entries) => {
                let source = entries@.dom();
                let view = |value: Value| if source.contains(value) {
                    (value@, entries@[value]@)
                } else {
                    arbitrary()
                };
                let key = |entry: (ValueView, ValueView)| canon_entry(entry.0, entry.1);
                assert(self@ =~= source.map(view));
                assert(source.injective_on(|value: Value| key(view(value)))) by {
                    assert forall|a: Value, b: Value|
                        source.contains(a) && source.contains(b)
                            && #[trigger] key(view(a)) == #[trigger] key(view(b)) implies a == b by {
                        lemma_canon_cmp_refl(canon(a@));
                    }
                }
                lemma_injective_map(source, view, key);
                lemma_canon_object_len(self@);
            },
        }
    }

    proof fn lemma_sorted_enumerations(&self)
        requires
            self.inv(),
        ensures
            match &self.repr {
                Repr::Empty => canon(ValueView::Object(self@))
                    == CanonView::Object(Seq::empty()),
                Repr::Frozen(entries) => forall|values: Seq<&(Value, Value)>|
                    values == entries@.as_ref() ==>
                        canon(ValueView::Object(self@)) == CanonView::Object(
                            #[trigger] canon_entries(values.map_values(entry_refs())),
                        ),
                Repr::BTree(entries) => forall|values: Seq<(&Value, &Value)>|
                    values.unref().to_set() == entries@.kv_pairs()
                        && vstd::std_specs::btree::increasing_seq(
                            values.map_values(|entry: (&Value, &Value)| *entry.0),
                        ) ==> canon(ValueView::Object(self@))
                            == CanonView::Object(#[trigger] canon_entries(values)),
            },
    {
        match &self.repr {
            Repr::Empty => {
                let empty = Seq::<(&Value, &Value)>::empty();
                lemma_canon_entries(empty);
                assert(empty.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@)).to_set()
                    =~= self@);
                assert(canon_entries(empty) =~= Seq::empty());
                assert(canon_sorted(canon_entries(empty))) by {
                    reveal(canon_sorted);
                }
                lemma_canon_object(self@, empty);
            },
            Repr::Frozen(entries) => {
                assert forall|values: Seq<&(Value, Value)>| values == entries@.as_ref() implies
                    canon(ValueView::Object(self@)) == CanonView::Object(
                        #[trigger] canon_entries(values.map_values(entry_refs())),
                    ) by {
                    assert(values.unref() =~= entries@);
                    self.lemma_frozen_enumeration(values);
                }
            },
            Repr::BTree(entries) => {
                assert forall|values: Seq<(&Value, &Value)>|
                    values.unref().to_set() == entries@.kv_pairs()
                        && vstd::std_specs::btree::increasing_seq(
                            values.map_values(|entry: (&Value, &Value)| *entry.0),
                        ) implies canon(ValueView::Object(self@))
                            == CanonView::Object(#[trigger] canon_entries(values)) by {
                    self.lemma_btree_enumeration(values);
                }
            },
        }
    }
}

impl View for Object {
    type V = crate::verify::value_specs::ObjectView;

    open(crate) spec fn view(&self) -> Self::V {
        self.deep_view()
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for Iter<'a> {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    closed spec fn remaining(&self) -> Seq<Self::Item> {
        match self.inner {
            iter::IterInner::Empty => Seq::empty(),
            iter::IterInner::Frozen(it) =>
                vstd::std_specs::iter::IteratorSpec::remaining(&it).map_values(entry_refs()),
            iter::IterInner::BTree(it) => vstd::std_specs::iter::IteratorSpec::remaining(&it),
        }
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        Seq::new(vstd::std_specs::iter::IteratorSpec::remaining(self).len(), |i: int| true)
    }

    closed spec fn decrease(&self) -> Option<nat> {
        match &self.inner {
            iter::IterInner::Empty => Some(0),
            iter::IterInner::Frozen(it) => vstd::std_specs::iter::IteratorSpec::decrease(it),
            iter::IterInner::BTree(it) => vstd::std_specs::iter::IteratorSpec::decrease(it),
        }
    }

    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < vstd::std_specs::iter::IteratorSpec::remaining(self).len() {
            Some(vstd::std_specs::iter::IteratorSpec::remaining(self)[index])
        } else {
            None
        }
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
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result == self@.len(),
            (canon(ValueView::Object(self@))->Object_0).len() == result,
    )]
    pub fn len(&self) -> usize {
        proof! {
            use_type_invariant(self);
            self.lemma_len();
            broadcast use vstd::std_specs::btree::axiom_spec_btree_map_len;
        }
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
    #[verus_verify]
    #[verus_spec(result =>
        ensures
            result.obeys_prophetic_iter_laws(),
            result.decrease() is Some,
            result.remaining().len() == self@.len(),
            canon(ValueView::Object(self@))
                == CanonView::Object(canon_entries(result.remaining())),
    )]
    pub fn iter_sorted(&self) -> Iter<'_> {
        proof! {
            lemma_canon_entries(Seq::empty());
            assert(canon_entries(Seq::empty()) =~= Seq::<CanonView>::empty());
            use_type_invariant(self);
            self.lemma_len();
            self.lemma_sorted_enumerations();
        }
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

#[verus_verify]
impl From<Object> for Value {
    #[inline]
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Object(o@),
    )]
    fn from(o: Object) -> Self {
        o.into_value()
    }
}

//! Stable coordinates and first-use types, shared by record and policy lowering.

use alloc::borrow::ToOwned;
use alloc::{string::String, vec::Vec};
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::FieldView;
use history_syntax::{Component, MAX_ARITY, Ty};
#[cfg(verus_keep_ghost)]
use junco_core::compile::*;
use junco_core::{FieldResolver, HistoryError};
use vstd::prelude::*;

#[path = "encode.rs"]
mod encode;
pub(crate) use encode::encode_record;
#[cfg(verus_keep_ghost)]
pub use encode::{encode_result, installed, numeric_values, prefix_result};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    vstd::set::group_set_lemmas};

pub open spec fn fields_view_of(rows: Seq<(String, Option<Ty>)>) -> RegistryView {
    rows.map_values(|p: (String, Option<Ty>)| (p.0@, p.1))
}

/// Coordinates are insertion order, not lexicographic order. A field without a type
/// may be mentioned by a variable before the first constant or record fixes its type.
pub struct FieldRegistry {
    entries: Vec<(String, Option<Ty>)>,
    capacity: usize,
}

impl FieldRegistry {
    pub fn new(capacity: usize) -> (s: Self)
        requires 1 <= capacity <= MAX_ARITY,
        ensures s.fields() == Seq::<(FieldView, Option<Ty>)>::empty(),
            s.capacity_spec() == capacity, registry_wf(s.fields(), capacity as nat),
    {
        assert!(capacity > 0 && capacity <= MAX_ARITY);
        Self { entries: Vec::new(), capacity }
    }

    pub closed spec fn rows(&self) -> Seq<(String, Option<Ty>)> { self.entries@ }

    pub proof fn lemma_fields(&self)
        ensures fields_view_of(self.rows()) == self.fields(),
    {}

    /// Borrow the registered names and types, in numeric coordinate order.
    pub fn entries(&self) -> (rows: &[(String, Option<Ty>)])
        ensures rows@ == self.rows(), fields_view_of(rows@) == self.fields(),
    { self.entries.as_slice() }

    pub fn snapshot(&self) -> (out: Vec<(String, Option<Ty>)>)
        ensures fields_view_of(out@) == self.fields(),
    {
        let mut out = Vec::with_capacity(self.entries.len());
        let mut i = 0;
        while i < self.entries.len()
            invariant i == out.len(), i <= self.entries.len(), fields_view_of(out@) == self.fields().take(i as int),
            decreases self.entries.len() - i,
        {
            let row = &self.entries[i];
            let ghost previous = out@;
            out.push((row.0.clone(), row.1));
            assert forall|j: int| 0 <= j <= i implies (#[trigger] fields_view_of(out@)[j]) == self.fields()[j] by {
                if j < i { assert(fields_view_of(previous)[j] == self.fields()[j]); }
            }
            assert(fields_view_of(out@) =~= self.fields().take(i + 1));
            i += 1;
        }
        out
    }
}

/// A single-coordinate addition or refinement changes no other name or type.
proof fn registered(a: RegistryView, b: RegistryView, cap: nat, i: int, f: FieldView, t: Option<Ty>)
    requires registry_wf(a, cap), 0 <= i <= a.len(), i < cap,
        if i < a.len() {
            a[i].0 == f && (t is Some && a[i].1 is Some ==> a[i].1 == t)
                && b == a.update(i, (f, if t is Some { t } else { a[i].1 }))
        } else { !registry_names(a).contains(f) && b == a.push((f,t)) },
    ensures registry_wf(b, cap), registry_extends(a, b),
        registry_names(b) == registry_names(a).insert(f),
        registry_ty(b) == (if t is Some { registry_ty(a).insert(f,t.unwrap()) } else { registry_ty(a) }),
{
    lemma_registry_named(a, f);
    assert(registry_wf(b, cap));
    lemma_registry_at(b, cap, i);
    if i < a.len() { lemma_registry_at(a, cap, i); }
    assert forall|g: FieldView| #[trigger] registry_names(b).contains(g) <==> registry_names(a).contains(g) || g == f by {
        lemma_registry_named(a, g); lemma_registry_named(b, g);
        if g != f && registry_names(b).contains(g) {
            let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).0 == g;
            assert(a[j].0 == g);
        }
        if g != f && registry_names(a).contains(g) {
            let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).0 == g;
            assert(b[j].0 == g);
        }
    }
    assert(registry_names(b) =~= registry_names(a).insert(f));
    assert forall|g: FieldView| g != f implies
        (#[trigger] registry_ty(b).contains_key(g) <==> registry_ty(a).contains_key(g))
        && (registry_ty(b).contains_key(g) ==> registry_ty(b)[g] == registry_ty(a)[g]) by {
        if registry_names(a).contains(g) {
            lemma_registry_named(a, g);
            let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).0 == g;
            assert(a[j] == b[j]);
            lemma_registry_at(a, cap, j); lemma_registry_at(b, cap, j);
        }
    }
    if let Some(tag) = t { assert(registry_ty(b) =~= registry_ty(a).insert(f, tag)); }
    else { assert(registry_ty(b) =~= registry_ty(a)); }
}

impl FieldResolver for FieldRegistry {
    closed spec fn fields(&self) -> RegistryView { fields_view_of(self.entries@) }
    closed spec fn capacity_spec(&self) -> nat { self.capacity as nat }
    fn capacity(&self) -> usize { self.capacity }

    fn resolve(&mut self, field: &str, ty: Option<Ty>) -> Result<Component, HistoryError> {
        let ghost a = self.fields();
        let mut i = 0;
        while i < self.entries.len()
            invariant i <= self.entries.len(), *self == *old(self),
                a == self.fields(), a == old(self).fields(), registry_wf(a, self.capacity as nat),
                forall|j: int| 0 <= j < i ==> (#[trigger] a[j]).0 != field@,
            decreases self.entries.len() - i,
        {
            if self.entries[i].0.as_str() == field {
                proof { lemma_registry_at(a, self.capacity as nat, i as int); }
                match (self.entries[i].1, ty) {
                    (Some(expected), Some(found)) if expected != found => {
                        return Err(HistoryError::FieldType { field: field.to_owned(), expected, found });
                    },
                    (None, Some(_)) => { self.entries[i].1 = ty; },
                    _ => {},
                }
                proof {
                    assert(self.fields() =~= a.update(i as int,
                        (field@, if ty is Some { ty } else { a[i as int].1 })));
                    registered(a, self.fields(), self.capacity as nat, i as int, field@, ty);
                }
                return Ok(Component(i as u8));
            }
            i += 1;
        }
        proof { lemma_registry_named(a, field@); }
        if i == self.capacity {
            return Err(HistoryError::FieldCapacity { field: field.to_owned(), capacity: self.capacity });
        }
        self.entries.push((field.to_owned(), ty));
        proof {
            assert(self.fields() =~= a.push((field@,ty)));
            registered(a, self.fields(), self.capacity as nat, i as int, field@, ty);
        }
        Ok(Component(i as u8))
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untyped_registration_refines_in_place_even_at_capacity() {
        let mut registry = FieldRegistry::new(1);
        assert_eq!(registry.resolve("name", None), Ok(Component(0)));
        assert_eq!(registry.resolve("name", Some(Ty::Str)), Ok(Component(0)));
        assert_eq!(registry.resolve("name", None), Ok(Component(0)));
        assert!(matches!(
            registry.resolve("name", Some(Ty::Int)),
            Err(HistoryError::FieldType {
                expected: Ty::Str,
                found: Ty::Int,
                ..
            })
        ));
        assert!(matches!(
            registry.resolve("other", None),
            Err(HistoryError::FieldCapacity { capacity: 1, .. })
        ));
        assert_eq!(registry.snapshot(), [(String::from("name"), Some(Ty::Str))]);
    }
}

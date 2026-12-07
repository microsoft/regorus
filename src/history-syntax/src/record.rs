//! Records store named values; their type environment exists only in proofs.

use alloc::{string::String, vec::Vec};
use core::fmt;
use vstd::prelude::*;

pub(crate) mod value;
pub use value::{Ty, Value};

#[cfg(verus_keep_ghost)]
use crate::{spec::records::*, verify::records::*};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{convert::IntoSpec, iter::IteratorSpec};

#[verus_verify]
#[verus_spec(result => ensures result == bytes_le(a@, b@))]
fn bytes_in_order(a: &[u8], b: &[u8]) -> bool {
    proof! { assert(a@.skip(0) =~= a@); assert(b@.skip(0) =~= b@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        i <= a.len(), i <= b.len(),
        bytes_le(a@, b@) == bytes_le(a@.skip(i as int), b@.skip(i as int)),
        decreases a.len() - i))]
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        proof! {
            assert(a@.skip(i as int).drop_first() =~= a@.skip(i + 1));
            assert(b@.skip(i as int).drop_first() =~= b@.skip(i + 1));
        }
        i += 1;
    }
    i == a.len()
}

#[allow(
    clippy::redundant_as_str,
    reason = "the UTF-8 byte specification is on str::as_bytes"
)]
#[verus_verify]
#[verus_spec(requires fields_sorted(old(rows)@), ensures
    fields_sorted(final(rows)@), stable_fields(old(rows)@.push(row), final(rows)@))]
fn insert_sorted<T>(rows: &mut Vec<(String, T)>, row: (String, T)) {
    let mut i = rows.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        i <= rows.len(), *rows == *old(rows),
        forall|j: int| i <= j < rows.len() ==> !field_le(#[trigger] rows@[j].0@, row.0@),
        decreases i))]
    while i > 0 && !bytes_in_order(rows[i - 1].0.as_str().as_bytes(), row.0.as_str().as_bytes()) {
        i -= 1;
    }
    proof! { lemma_insert_sorted(rows@, i as int, row); }
    rows.insert(i, row);
}

/// Stable insertion needs no scratch buffer. Reverse-sorted input is quadratic;
/// valid store records and rule heads have at most MAX_ARITY distinct fields.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_spec(result => ensures
    fields_sorted(result@),
    forall|items: Seq<(F, T)>| F::obeys_into_spec() && #[trigger] field_input(fields, items)
        ==> stable_fields(convert_fields(items), result@),
)]
pub(crate) fn sorted_fields<F: Into<String>, T, I: IntoIterator<Item = (F, T)>>(
    fields: I,
) -> Vec<(String, T)> {
    let convert = I::into_iter;
    let mut iter = convert(fields);
    proof_decl! { let ghost original = iter; }
    proof_decl! { let ghost mut taken = Seq::<(F, T)>::empty(); }
    let mut rows = Vec::new();
    proof! { assert(convert_fields(taken) =~= rows@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        fields_sorted(rows@),
        call_ensures(convert, (fields,), original),
        original.obeys_prophetic_iter_laws() == iter.obeys_prophetic_iter_laws(),
        iter.obeys_prophetic_iter_laws() ==> taken + iter.remaining() == original.remaining(),
        F::obeys_into_spec() ==> stable_fields(convert_fields(taken), rows@),
    ))]
    loop {
        proof_decl! { let ghost remaining = iter.remaining(); }
        match iter.next() {
            Some((field, value)) => {
                let name = field.into();
                proof_decl! { let ghost before = rows@; }
                insert_sorted(&mut rows, (name, value));
                proof! {
                    if original.obeys_prophetic_iter_laws() {
                        assert(taken.push((field, value)) + iter.remaining() =~= taken + remaining);
                    }
                    if F::obeys_into_spec() {
                        assert(convert_fields(taken.push((field, value))) =~= convert_fields(taken).push((name, value)));
                        lemma_stable_push(convert_fields(taken), before, (name, value));
                        assert forall|f: FieldView| #[trigger] rows_at(convert_fields(taken).push((name, value)), f) == #[trigger] rows_at(rows@, f) by {
                            assert(rows_at(before.push((name, value)), f) == rows_at(rows@, f));
                        }
                    }
                    taken = taken.push((field, value));
                }
            }
            None => {
                proof! {
                    assert forall|items: Seq<(F, T)>| F::obeys_into_spec() && #[trigger] field_input(fields, items)
                        implies stable_fields(convert_fields(items), rows@) by {
                        assert(original.obeys_prophetic_iter_laws());
                        assert(taken =~= original.remaining());
                    }
                }
                return rows;
            }
        }
    }
}

/// A record in stable field-name order. Duplicate names are retained for store validation.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Record(Vec<(String, Value)>);

#[cfg(verus_keep_ghost)]
verus! {
impl Record {
    pub closed spec fn field_seq(&self) -> Seq<(String, Value)> { self.0@ }
    #[verifier::type_invariant]
    spec fn sorted(self) -> bool { fields_sorted(self.field_seq()) }
}
}

#[verus_verify]
impl Clone for Record {
    #[verus_spec(copy => ensures copy.field_seq() == self.field_seq(), copy@ == self@)]
    fn clone(&self) -> Self {
        proof! { use_type_invariant(self); }
        let mut rows = Vec::with_capacity(self.0.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.0.len(),
            rows@ == self.0@.take(i as int), decreases self.0.len() - i))]
        while i < self.0.len() {
            let (field, value) = &self.0[i];
            rows.push((field.clone(), value.clone()));
            proof! { assert(rows@ =~= self.0@.take(i + 1)); }
            i += 1;
        }
        proof! { assert(rows@ =~= self.0@); }
        Self(rows)
    }
}

#[verus_verify]
impl Record {
    /// Sorts by field name without discarding duplicates or reordering equal names.
    #[verus_spec(result => ensures
        fields_sorted(result.field_seq()),
        forall|items: Seq<(F, Value)>| F::obeys_into_spec() && #[trigger] field_input(fields, items)
            ==> stable_fields(convert_fields(items), result.field_seq())
                && result@ == fields_view(convert_fields(items)),
    )]
    pub fn new<F: Into<String>, I: IntoIterator<Item = (F, Value)>>(fields: I) -> Self {
        let rows = sorted_fields(fields);
        proof! {
            assert forall|items: Seq<(F, Value)>| F::obeys_into_spec() && #[trigger] field_input(fields, items)
                implies stable_fields(convert_fields(items), rows@) && fields_view(rows@) == fields_view(convert_fields(items)) by {
                lemma_stable_view(convert_fields(items), rows@);
            }
        }
        Self(rows)
    }

    /// All fields in stored order, including duplicates.
    #[verus_spec(result => ensures result@ == self.field_seq(), fields_sorted(result@))]
    pub fn fields(&self) -> &[(String, Value)] {
        proof! { use_type_invariant(self); }
        self.0.as_slice()
    }

    /// Returns the first value with this name, or `None` when the field is absent.
    #[verus_spec(result => ensures match result {
        Some(v) => self@.contains_key(field@) && self@[field@] == v@,
        None => !self@.contains_key(field@),
    })]
    pub fn get(&self, field: &str) -> Option<&Value> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            i <= self.0.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.0@[j]).0@ != field@,
            decreases self.0.len() - i))]
        while i < self.0.len() {
            if self.0[i].0.as_str() == field {
                proof! { lemma_first_field(self.0@, i as int, field@); }
                return Some(&self.0[i].1);
            }
            i += 1;
        }
        proof! { field_names(self.0@).to_set_ensures(); }
        None
    }
}

impl fmt::Display for Record {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (i, (name, value)) in self.0.iter().enumerate() {
            if i != 0 {
                f.write_str(", ")?;
            }
            write!(f, "{name}: {value}")?;
        }
        f.write_str("}")
    }
}

//! Named record fields, their first-match semantics, and ghost type environments.

pub use crate::record::value::{
    ValueView, lemma_value_bytes_injective, value_bytes, value_ty, value_view,
};
use crate::record::{Record, Ty, Value};
pub use crate::spec::dsl::*;
pub use crate::verify::records::lemma_lub_iff_pairwise;
use alloc::string::String;
use vstd::prelude::*;
use vstd::std_specs::convert::IntoSpec;
use vstd::std_specs::iter::IteratorSpec;
use vstd::utf8::encode_utf8;

verus! {

pub type FieldView = Seq<char>;
pub type RecordView = Map<FieldView, ValueView>;
pub type TyMap = Map<FieldView, Ty>;

/// Rust string order is lexicographic on UTF-8 bytes.
pub open spec fn bytes_le(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    a.len() == 0 || (b.len() != 0 && (a[0] < b[0]
        || (a[0] == b[0] && bytes_le(a.drop_first(), b.drop_first()))))
}

pub open spec fn field_le(a: FieldView, b: FieldView) -> bool {
    bytes_le(encode_utf8(a), encode_utf8(b))
}

pub open spec fn fields_sorted<T>(rows: Seq<(String, T)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rows.len() ==>
        field_le(#[trigger] rows[i].0@, #[trigger] rows[j].0@)
}

pub open spec fn named<T>(f: FieldView) -> spec_fn((String, T)) -> bool {
    |r: (String, T)| r.0@ == f
}

pub open spec fn rows_at<T>(rows: Seq<(String, T)>, f: FieldView) -> Seq<(String, T)> {
    rows.filter(named(f))
}

/// Equal-name entries retain both their multiplicity and their input order.
pub open spec fn stable_fields<T>(input: Seq<(String, T)>, output: Seq<(String, T)>) -> bool {
    input.len() == output.len() && forall|f: FieldView|
        #[trigger] rows_at(input, f) == #[trigger] rows_at(output, f)
}

pub open spec fn convert_fields<F: Into<String>, T>(items: Seq<(F, T)>) -> Seq<(String, T)> {
    items.map_values(|p: (F, T)| (p.0.into_spec(), p.1))
}

/// Concrete item sequence of an `IntoIterator` whose iterator specifies its yields.
#[verifier::prophetic]
pub open spec fn field_input<I: IntoIterator>(input: I, items: Seq<I::Item>) -> bool {
    forall|iter: I::IntoIter| #[trigger] call_ensures(I::into_iter, (input,), iter)
        ==> iter.obeys_prophetic_iter_laws() && iter.remaining() == items
}

pub open spec fn field_names<T>(rows: Seq<(String, T)>) -> Seq<FieldView> {
    rows.map_values(|r: (String, T)| r.0@)
}

/// The map of a field sequence, taking the first value even when names repeat.
pub open spec fn fields_view(rows: Seq<(String, Value)>) -> RecordView {
    Map::new(field_names(rows).to_set(), |f| rows_at(rows, f)[0].1@)
}

pub open spec fn record_view(r: Record) -> RecordView {
    fields_view(r.field_seq())
}

impl View for Record {
    type V = RecordView;
    open spec fn view(&self) -> RecordView { record_view(*self) }
}

pub open spec fn record_wf(r: Record) -> bool {
    fields_sorted(r.field_seq()) && field_names(r.field_seq()).no_duplicates()
}

pub open spec fn record_ty(r: RecordView) -> TyMap {
    Map::new(r.dom(), |f| value_ty(r[f]))
}

pub open spec fn ty_le(a: TyMap, b: TyMap) -> bool {
    a.dom().subset_of(b.dom()) && forall|f: FieldView| #[trigger] a.contains_key(f) ==> a[f] == b[f]
}

pub open spec fn compatible(a: TyMap, b: TyMap) -> bool {
    forall|f: FieldView| #[trigger] a.contains_key(f) && b.contains_key(f) ==> a[f] == b[f]
}

pub open spec fn join(a: TyMap, b: TyMap) -> TyMap {
    a.union_prefer_right(b)
}

pub open spec fn upper_bound(types: Seq<TyMap>, g: TyMap) -> bool {
    forall|i: int| 0 <= i < types.len() ==> ty_le(#[trigger] types[i], g)
}

pub open spec fn lub_exists(types: Seq<TyMap>) -> bool {
    exists|g: TyMap| #[trigger] upper_bound(types, g)
}

} // verus!

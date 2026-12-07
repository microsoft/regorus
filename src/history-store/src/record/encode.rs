//! Sparse record encoding. Registration and interning happen in the same sorted scan.

use super::FieldRegistry;
use crate::store::Event as NumericEvent;
use history_syntax::{MAX_ARITY, Record, Value};
use junco_core::{
    FieldResolver, FlatEncoder, HistoryError, limits::Limits, observation::ObservationWorld,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use {
    alloc::string::String,
    history_syntax::{Component, Ty, spec::records::*, verify::records::lemma_first_field},
    junco_core::{
        compile::*,
        spec::semantics::{input_error, resource_error},
        verify::{encoding as enc, record_language as lang},
    },
    vstd::utf8::{encode_utf8, encode_utf8_decode_utf8},
};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

pub open spec fn numeric_values(n: NumericEvent) -> Seq<u64> {
    n@.map(|_: int, v: nat| v as u64)
}

/// The exact names and permanent tags after registering a duplicate-free prefix.
pub open spec fn installed(before: RegistryView, after: RegistryView, rows: Seq<(String, Value)>) -> bool {
    let r = fields_view(rows);
    &&& field_names(rows).no_duplicates()
    &&& registry_names(after) == registry_names(before) + r.dom()
    &&& compatible(registry_ty(before), record_ty(r))
    &&& registry_ty(after) == join(registry_ty(before), record_ty(r))
    &&& ty_le(record_ty(r), registry_ty(after))
}

/// A failed lookup has not registered its offending row. A byte error, on the
/// other hand, occurs *after* registration and therefore retains that row too.
pub open spec fn prefix_result(before: RegistryView, after: RegistryView, rows: Seq<(String, Value)>,
    end: int, result: Result<NumericEvent,HistoryError>) -> bool {
    &&& 0 <= end <= rows.len()
    &&& installed(before, after, rows.take(end))
    &&& match result {
        Ok(_) => end == rows.len(),
        Err(HistoryError::DuplicateField { field }) => 0 < end < rows.len()
            && rows[end-1].0@ == field@ && rows[end].0@ == field@,
        Err(HistoryError::FieldType { field, .. }) | Err(HistoryError::FieldCapacity { field, .. }) =>
            end < rows.len() && rows[end].0@ == field@ && !fields_view(rows.take(end)).contains_key(field@),
        Err(e) => end > 0 && resource_error(e),
    }
}

pub open spec fn encode_result(before: RegistryView, after: RegistryView, book: enc::Codebook<Value>,
    cap: nat, record: Record, result: Result<NumericEvent,HistoryError>) -> bool {
    let old_ty = registry_ty(before);
    let r = record@;
    &&& exists|end: int| #[trigger] prefix_result(before, after, record.field_seq(), end, result)
    &&& match result {
        Ok(n) => record_wf(record) && compatible(old_ty, record_ty(r))
            && registry_ty(after) == join(old_ty, record_ty(r)) && ty_le(record_ty(r), registry_ty(after))
            && registry_names(after) == registry_names(before) + r.dom()
            && lang::record_encoded(after, book, r, numeric_values(n))
            && enc::event_representation(numeric_values(n), n@),
        Err(HistoryError::DuplicateField { field }) => !record_wf(record) && r.contains_key(field@),
        Err(HistoryError::FieldType { field, expected, found }) => old_ty.contains_key(field@)
            && old_ty[field@] == expected && r.contains_key(field@) && record_ty(r)[field@] == found
            && expected != found && !compatible(old_ty, record_ty(r)),
        Err(HistoryError::FieldCapacity { field, capacity }) => capacity == cap && r.contains_key(field@)
            && !registry_names(after).contains(field@) && after.len() == cap
            && (registry_names(before) + r.dom()).len() > cap,
        Err(e) => resource_error(e),
    }
    &&& record_wf(record) && compatible(old_ty, record_ty(r)) && (registry_names(before) + r.dom()).len() <= cap
        ==> (result matches Err(e) ==> !input_error(e))
}

// A name appearing before the current row must also appear immediately before it.
proof fn bytes_antisymmetric(a: Seq<u8>, b: Seq<u8>)
    requires bytes_le(a,b), bytes_le(b,a), ensures a == b, decreases a.len(),
{
    if a.len() > 0 {
        bytes_antisymmetric(a.drop_first(), b.drop_first());
        assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
            if j > 0 { assert(a.drop_first()[j-1] == b.drop_first()[j-1]); }
        }
        assert(a =~= b);
    }
}

proof fn fresh_name(rows: Seq<(String, Value)>, i: int)
    requires fields_sorted(rows), 0 <= i < rows.len(), i == 0 || rows[i-1].0@ != rows[i].0@,
    ensures !fields_view(rows.take(i)).contains_key(rows[i].0@),
        forall|j: int| 0 <= j < i ==> (#[trigger] rows[j]).0@ != rows[i].0@,
{
    assert forall|j: int| 0 <= j < i implies (#[trigger] rows[j]).0@ != rows[i].0@ by {
        if j < i-1 && rows[j].0@ == rows[i].0@ {
            assert(field_le(rows[j].0@, rows[i-1].0@));
            assert(field_le(rows[i-1].0@, rows[i].0@));
            bytes_antisymmetric(encode_utf8(rows[i].0@), encode_utf8(rows[i-1].0@));
            encode_utf8_decode_utf8(rows[i].0@); encode_utf8_decode_utf8(rows[i-1].0@);
        }
    }
    let names = field_names(rows.take(i));
    assert forall|j: int| 0 <= j < i implies #[trigger] names[j] != rows[i].0@ by { assert(names[j] == rows[j].0@); }
    names.to_set_ensures();
}

proof fn push_row(rows: Seq<(String,Value)>, row: (String,Value))
    requires !fields_view(rows).contains_key(row.0@), field_names(rows).no_duplicates(),
    ensures fields_view(rows.push(row)) == fields_view(rows).insert(row.0@, row.1@),
        field_names(rows.push(row)).no_duplicates(),
{
    let f = row.0@;
    let names = field_names(rows);
    names.to_set_ensures();
    assert(field_names(rows.push(row)) =~= names.push(f));
    assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] rows.push(row)[j]).0@ != f by { assert(names[j] == rows[j].0@); }
    lemma_first_field(rows.push(row), rows.len() as int, f);
    assert forall|g: FieldView| g != f implies #[trigger] rows_at(rows.push(row), g) == rows_at(rows, g) by {
        rows.lemma_filter_push(row, named::<Value>(g));
    }
    assert(names.push(f).to_set() =~= names.to_set().insert(f)) by {
        names.push(f).to_set_ensures();
        assert forall|g: FieldView| #[trigger] names.push(f).contains(g) implies names.contains(g) || g == f by {
            let j = names.push(f).index_of(g);
            if j < names.len() { assert(names[j] == g); }
        }
        assert forall|g: FieldView| #[trigger] names.contains(g) implies names.push(f).contains(g) by {
            assert(names.push(f)[names.index_of(g)] == g);
        }
    }
    assert forall|g: FieldView| g != f && #[trigger] fields_view(rows).contains_key(g) implies
        fields_view(rows.push(row))[g] == fields_view(rows)[g] by { assert(rows_at(rows.push(row), g) == rows_at(rows, g)); }
    assert(fields_view(rows.push(row)) =~= fields_view(rows).insert(f,row.1@));
}

proof fn install_row(before: RegistryView, a: RegistryView, b: RegistryView, cap: nat,
    rows: Seq<(String,Value)>, row: (String,Value), c: Component)
    requires registry_wf(a,cap), installed(before,a,rows), !fields_view(rows).contains_key(row.0@),
        registry_names(b) == registry_names(a).insert(row.0@),
        registry_ty(b) == registry_ty(a).insert(row.0@,value_ty(row.1@)),
        if c.0 < a.len() { a[c.0 as int].0 == row.0@ && (a[c.0 as int].1 is Some ==>
            a[c.0 as int].1 == Some(value_ty(row.1@))) } else { !registry_names(a).contains(row.0@) },
    ensures installed(before,b,rows.push(row)),
{
    let f = row.0@; let tag = value_ty(row.1@);
    push_row(rows,row);
    if c.0 < a.len() { lemma_registry_at(a,cap,c.0 as int); }
    let r = fields_view(rows); let s = fields_view(rows.push(row));
    assert(record_ty(s) =~= record_ty(r).insert(f,tag));
    assert(registry_names(b) =~= registry_names(before) + s.dom());
    assert(registry_ty(b) =~= join(registry_ty(before),record_ty(s)));
}

proof fn capacity_failure(before: RegistryView, after: RegistryView, cap: nat, rows: Seq<(String,Value)>, i: int)
    requires registry_wf(after,cap), after.len() == cap, 0 <= i < rows.len(),
        !registry_names(after).contains(rows[i].0@), installed(before,after,rows.take(i)),
    ensures (registry_names(before) + fields_view(rows).dom()).len() > cap,
{
    let names = after.map_values(|p:(FieldView, Option<Ty>)| p.0);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies names[i] != names[j] by { assert(after[i].0 != after[j].0); }
    names.unique_seq_to_set();
    assert(field_names(rows.take(i)) =~= field_names(rows).take(i));
    assert(field_names(rows)[i] == rows[i].0@);
    vstd::set_lib::lemma_len_subset(registry_names(after).insert(rows[i].0@), registry_names(before) + fields_view(rows).dom());
}

proof fn encode_slot(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView, slots: Seq<u64>,
    c: Component, v: Value, id: u64)
    requires registry_wf(fields,book.len()), c.0 < fields.len(), lang::record_encoded(fields,book,r,slots),
        enc::encoded(book,lang::value_equality(),c,v,id),
    ensures lang::record_encoded(fields,book,r.insert(fields[c.0 as int].0,v@),slots.update(c.0 as int,id)),
{
    let f = fields[c.0 as int].0;
    let s = r.insert(f,v@); let out = slots.update(c.0 as int,id);
    let j = choose|j: int| 0 <= j < book[c.0 as int].len() && (#[trigger] book[c.0 as int][j]).1 == id
        && lang::value_equality()(c,v,book[c.0 as int][j].0);
    assert(lang::value_receipt(book,c,v@,id));
    assert forall|g: FieldView| #[trigger] s.contains_key(g) implies exists|k:int| 0 <= k < fields.len() && fields[k].0 == g by {
        if g == f { assert(fields[c.0 as int].0 == g); }
    }
    assert forall|k: int| 0 <= k < slots.len() implies lang::sparse_slot(fields,book,s,k,#[trigger] out[k]) by {
        assert(lang::sparse_slot(fields,book,r,k,slots[k]));
        if k != c.0 && k < fields.len() { assert(fields[k].0 != f); }
    }
}

pub(crate) fn encode_record<M: FlatEncoder<Value>, L: Limits>(reg: &mut FieldRegistry, encoder: &mut M,
    record: &Record, limits: &mut L, world: &mut ObservationWorld) -> (result: Result<NumericEvent,HistoryError>)
    requires registry_wf(old(reg).fields(),old(reg).capacity_spec()),
        old(encoder).state_wf(), encoder_wf(*old(encoder)), old(encoder).errors_are_resource(),
        old(encoder).maps().len() == old(reg).capacity_spec(),
        M::domain() == lang::value_domain(), M::equality() == lang::value_equality(),
    ensures registry_wf(final(reg).fields(),old(reg).capacity_spec()),
        final(reg).capacity_spec() == old(reg).capacity_spec(), registry_extends(old(reg).fields(),final(reg).fields()),
        final(encoder).state_wf(), encoder_wf(*final(encoder)), final(encoder).errors_are_resource(),
        final(encoder).restoration() == old(encoder).restoration(),
        final(encoder).maps().len() == old(encoder).maps().len(), enc::extends(old(encoder).maps(),final(encoder).maps(),M::equality()),
        encode_result(old(reg).fields(),final(reg).fields(),final(encoder).maps(),old(reg).capacity_spec(),*record,result),
{
    let width = reg.capacity();
    let rows = record.fields();
    let mut slots = [0u64; MAX_ARITY];
    let ghost before = reg.fields(); let ghost initial = encoder.maps();
    let ghost empty = rows@.take(0);
    proof {
        assert(fields_view(empty) =~= Map::empty());
        assert(join(registry_ty(before),record_ty(fields_view(empty))) =~= registry_ty(before));
        assert(registry_names(before) + fields_view(empty).dom() =~= registry_names(before));
        assert(lang::record_encoded(before,initial,fields_view(empty),slots@.take(width as int)));
    }
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), rows@ == record.field_seq(), fields_sorted(rows@),
            width == old(reg).capacity_spec(), width == reg.capacity_spec(), before == old(reg).fields(),
            registry_wf(reg.fields(),width as nat), registry_extends(before,reg.fields()),
            initial == old(encoder).maps(), initial.len() == width, encoder.maps().len() == width,
            encoder.state_wf(), encoder_wf(*encoder), encoder.errors_are_resource(),
            encoder.restoration() == old(encoder).restoration(), enc::extends(initial,encoder.maps(),M::equality()),
            M::domain() == lang::value_domain(), M::equality() == lang::value_equality(),
            installed(before,reg.fields(),rows@.take(i as int)),
            lang::record_encoded(reg.fields(),encoder.maps(),fields_view(rows@.take(i as int)),slots@.take(width as int)),
        decreases rows.len() - i,
    {
        let row = &rows[i]; let name = row.0.as_str();
        let ghost prior = reg.fields(); let ghost book = encoder.maps(); let ghost prefix = rows@.take(i as int);
        if i > 0 && rows[i-1].0.as_str() == name {
            let result = Err(HistoryError::DuplicateField { field: row.0.clone() });
            proof {
                assert(field_names(rows@)[i as int] == name@ && field_names(rows@)[i-1] == name@);
                field_names(rows@).to_set_ensures();
                assert(prefix_result(before,prior,rows@,i as int,result));
            }
            return result;
        }
        proof {
            fresh_name(rows@,i as int); lemma_first_field(rows@,i as int,name@);
            assert(prefix.push(*row) =~= rows@.take(i+1));
        }
        let c = match reg.resolve(name,Some(row.1.ty())) {
            Err(e) => {
                proof {
                    if e is FieldCapacity { capacity_failure(before,prior,width as nat,rows@,i as int); }
                    assert(prefix_result(before,prior,rows@,i as int,Err(e)));
                }
                return Err(e);
            },
            Ok(c) => c,
        };
        proof {
            lemma_registry_transitive(before,prior,reg.fields());
            if c.0 >= prior.len() {
                lemma_registry_named(prior,name@);
                assert forall|j: int| 0 <= j < prior.len() implies (#[trigger] prior[j]).0 != name@ by {
                    assert(reg.fields()[j].0 == prior[j].0);
                    assert(reg.fields()[c.0 as int].0 == name@);
                }
            }
            install_row(before,prior,reg.fields(),width as nat,prefix,*row,c);
        }
        let encoded = encoder.encode(c,&row.1,limits,world);
        proof { enc::lemma_extends_transitive(initial,book,encoder.maps(),M::equality()); }
        let id = match encoded {
            Ok(id) => id,
            Err(e) => {
                proof { assert(prefix_result(before,reg.fields(),rows@,i+1,Err(e))); }
                return Err(e);
            },
        };
        let ghost old_slots = slots@.take(width as int);
        slots[c.0 as usize] = id;
        proof {
            lang::lemma_record_extends(prior,reg.fields(),book,encoder.maps(),fields_view(prefix),old_slots);
            encode_slot(reg.fields(),encoder.maps(),fields_view(prefix),old_slots,c,row.1,id);
            assert(slots@.take(width as int) =~= old_slots.update(c.0 as int,id));
            push_row(prefix,*row);
        }
        i += 1;
    }
    let n = NumericEvent::from_encoded(&slots[..width]);
    proof {
        assert(rows@.take(i as int) =~= rows@);
        assert(numeric_values(n) =~= slots@.take(width as int));
        assert(prefix_result(before,reg.fields(),rows@,i as int,Ok(n)));
    }
    Ok(n)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::Store;
    use history_syntax::Ty;
    use junco_core::limits::Unmetered;

    #[test]
    fn duplicate_wins_before_type_or_capacity_and_keeps_the_prefix() {
        let store = Store::new(1).unwrap();
        let row = Record::new([
            ("b", Value::int(2)),
            ("a", Value::int(1)),
            ("a", Value::str("wrong")),
        ]);
        let result = store.encode_record(&row, &mut Unmetered, &mut ObservationWorld);
        assert!(matches!(result, Err(HistoryError::DuplicateField { field }) if field == "a"));
        assert_eq!(
            store.fields(),
            [(alloc::string::String::from("a"), Some(Ty::Int))]
        );

        let over = Record::new([("a", Value::int(1)), ("b", Value::str("new"))]);
        assert!(
            matches!(store.encode_record(&over, &mut Unmetered, &mut ObservationWorld),
            Err(HistoryError::FieldCapacity { field, capacity: 1 }) if field == "b")
        );
        let conflict = Record::new([("a", Value::str("wrong")), ("b", Value::int(2))]);
        assert!(
            matches!(store.encode_record(&conflict, &mut Unmetered, &mut ObservationWorld),
            Err(HistoryError::FieldType { field, expected: Ty::Int, found: Ty::Str }) if field == "a")
        );
    }

    #[test]
    fn byte_limit_keeps_the_failing_fields_type_but_not_later_fields() {
        use junco_core::limits::LimitError;
        struct NoMemory;
        impl Limits for NoMemory {
            fn checkpoint(&mut self) -> Result<(), LimitError> {
                Ok(())
            }
            fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
                Ok(())
            }
            fn enforce_memory(&mut self) -> Result<(), LimitError> {
                Err(LimitError::MemoryLimitExceeded { usage: 1, limit: 0 })
            }
        }
        let store = Store::new(2).unwrap();
        let row = Record::new([
            ("a", Value::str("unique-byte-limit-regression")),
            ("z", Value::int(2)),
        ]);
        assert!(matches!(
            store.encode_record(&row, &mut NoMemory, &mut ObservationWorld),
            Err(HistoryError::Limit(_))
        ));
        assert_eq!(
            store.fields(),
            [(alloc::string::String::from("a"), Some(Ty::Str))]
        );
    }
}

//! Refinement of a named rule through field resolution and constant interning.
//! Zero denotes absence. Only present values need a receipt in a coordinate's codebook.

use crate::compile::{RegistryView, field_at_coord, registry_extends, registry_wf};
use crate::flat::verify as portable;
use crate::flat::{FlatHead, FlatPair, FlatRegex, FlatRule, FlatTerm, FlatTest};
use crate::spec::semantics as dsl;
use crate::verify::{encoding as enc, flatten as named, history_specs as kernel};
use alloc::boxed::Box;
use history_syntax::spec::records::*;
use history_syntax::{Comparison, Component, Record, Rule, Value};
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

pub open spec fn value_equality() -> enc::Equality<Value> {
    |_: Component, a: Value, b: Value| a@ == b@
}

pub open spec fn value_domain() -> enc::Domain<Value> { |_: Component, _: Value| true }

/// The physical receipt is an association at this coordinate, not just a global ID.
pub open spec fn value_receipt(book: enc::Codebook<Value>, c: Component, v: ValueView, id: u64) -> bool {
    c.0 < book.len() && id > 0 && exists|j: int| 0 <= j < book[c.0 as int].len()
        && (#[trigger] book[c.0 as int][j]).0@ == v && book[c.0 as int][j].1 == id
}

pub proof fn lemma_byte_receipt(book: enc::Codebook<Value>, c: Component, j: int, v: ValueView, id: u64)
    requires c.0 < book.len(), 0 <= j < book[c.0 as int].len(), id > 0,
        book[c.0 as int][j].1 == id, value_bytes(book[c.0 as int][j].0@) == value_bytes(v),
    ensures value_receipt(book, c, v, id),
{
    lemma_value_bytes_injective(book[c.0 as int][j].0@, v);
}

proof fn lemma_receipt_equality(book: enc::Codebook<Value>, c: Component,
    a: ValueView, b: ValueView, x: u64, y: u64)
    requires enc::maps_wf(book, value_equality(), value_domain()),
        value_receipt(book, c, a, x), value_receipt(book, c, b, y),
    ensures (a == b) == (x == y),
{
    let rows = book[c.0 as int];
    let i = choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).0@ == a && rows[i].1 == x;
    let j = choose|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).0@ == b && rows[j].1 == y;
    assert(value_equality()(enc::field_at(c.0 as int), rows[i].0, rows[j].0) == (rows[i].1 == rows[j].1));
}

proof fn lemma_constant_receipt(book: enc::Codebook<Value>, c: Component, v: Value, id: u64)
    requires enc::encoded(book, value_equality(), c, v, id),
    ensures value_receipt(book, c, v@, id),
{
    let i = choose|i: int| 0 <= i < book[c.0 as int].len() && book[c.0 as int][i].1 == id
        && value_equality()(c, v, book[c.0 as int][i].0);
    assert(book[c.0 as int][i].0@ == v@);
}

pub open spec fn sparse_slot(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView,
    i: int, id: u64) -> bool {
    if i < fields.len() && r.contains_key(fields[i].0) {
        value_receipt(book, enc::field_at(i), r[fields[i].0], id)
    } else { id == 0 }
}

pub open spec fn record_encoded(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView,
    event: Seq<u64>) -> bool {
    event.len() == book.len() && fields.len() <= book.len()
        && (forall|f: FieldView| #[trigger] r.contains_key(f) ==> exists|i: int| 0 <= i < fields.len() && fields[i].0 == f)
        && forall|i: int| 0 <= i < event.len() ==> sparse_slot(fields, book, r, i, #[trigger] event[i])
}

pub open spec fn record_relation(fields: RegistryView, book: enc::Codebook<Value>) -> spec_fn(RecordView, Seq<u64>) -> bool {
    |r: RecordView, n: Seq<u64>| record_encoded(fields, book, r, n)
}

pub open spec fn word_encoded(fields: RegistryView, book: enc::Codebook<Value>, records: Seq<RecordView>, word: Seq<Seq<u64>>) -> bool {
    enc::pointwise(records, word, record_relation(fields, book))
}

/// No receipt is needed for an absent field. Receipts for precisely the record's domain
/// suffice to construct its entire capacity-sized row, including unregistered padding.
pub open spec fn record_covered(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView) -> bool {
    forall|f: FieldView| #[trigger] r.contains_key(f) ==> exists|c: Component, id: u64|
        field_at_coord(fields, c, f) && value_receipt(book, c, r[f], id)
}

pub proof fn lemma_sparse_encoding(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView)
    requires registry_wf(fields, book.len()),
    ensures record_covered(fields, book, r) == exists|e: Seq<u64>| #[trigger] record_encoded(fields, book, r, e),
{
    if record_covered(fields, book, r) {
        let e = Seq::new(book.len(), |i: int| if i < fields.len() && r.contains_key(fields[i].0) {
            choose|id: u64| value_receipt(book, enc::field_at(i), r[fields[i].0], id)
        } else { 0u64 });
        assert forall|i: int| 0 <= i < book.len() implies sparse_slot(fields, book, r, i, #[trigger] e[i]) by {
            if i < fields.len() && r.contains_key(fields[i].0) {
                let f = fields[i].0;
                let (c, id) = choose|c: Component, id: u64| field_at_coord(fields, c, f) && value_receipt(book, c, r[f], id);
                assert(c.0 as int == i);
                assert(c == enc::field_at(i));
            }
        }
        assert forall|f: FieldView| #[trigger] r.contains_key(f) implies exists|i: int| 0 <= i < fields.len() && fields[i].0 == f by {
            let (c, id) = choose|c: Component, id: u64| field_at_coord(fields, c, f) && value_receipt(book, c, r[f], id);
            assert(fields[c.0 as int].0 == f);
        }
        assert(record_encoded(fields, book, r, e));
    }
    if exists|e: Seq<u64>| #[trigger] record_encoded(fields, book, r, e) {
        let e = choose|e: Seq<u64>| record_encoded(fields, book, r, e);
        assert forall|f: FieldView| #[trigger] r.contains_key(f) implies exists|c: Component, id: u64|
            field_at_coord(fields, c, f) && value_receipt(book, c, r[f], id) by {
            let i = choose|i: int| 0 <= i < fields.len() && fields[i].0 == f;
            assert(field_at_coord(fields, enc::field_at(i), f));
            assert(value_receipt(book, enc::field_at(i), r[f], e[i]));
        }
    }
}

pub proof fn lemma_sparse_word_encoding(fields: RegistryView, book: enc::Codebook<Value>, h: Seq<RecordView>)
    requires registry_wf(fields, book.len()),
    ensures (forall|i: int| 0 <= i < h.len() ==> record_covered(fields, book, #[trigger] h[i]))
        == exists|w: Seq<Seq<u64>>| #[trigger] word_encoded(fields, book, h, w),
{
    assert forall|i: int| #![trigger h[i]] 0 <= i < h.len() implies (record_covered(fields, book, h[i])
        == exists|e: Seq<u64>| #[trigger] record_encoded(fields, book, h[i], e)) by { lemma_sparse_encoding(fields, book, h[i]); }
    if forall|i: int| 0 <= i < h.len() ==> record_covered(fields, book, #[trigger] h[i]) {
        let w = Seq::new(h.len(), |i: int| choose|e: Seq<u64>| record_encoded(fields, book, h[i], e));
        assert(word_encoded(fields, book, h, w));
    }
}

/// Old zero padding remains absent even when another rule later registers a new name.
pub proof fn lemma_record_extends(before: RegistryView, after: RegistryView, old_book: enc::Codebook<Value>,
    book: enc::Codebook<Value>, r: RecordView, event: Seq<u64>)
    requires registry_wf(before, book.len()), registry_wf(after, book.len()), registry_extends(before, after),
        old_book.len() == book.len(), enc::extends(old_book, book, value_equality()),
        record_encoded(before, old_book, r, event),
    ensures record_encoded(after, book, r, event),
{
    assert forall|f: FieldView| #[trigger] r.contains_key(f) implies exists|i: int| 0 <= i < after.len() && after[i].0 == f by {
        let i = choose|i: int| 0 <= i < before.len() && before[i].0 == f;
        assert(after[i].0 == f);
    }
    assert forall|i: int| 0 <= i < event.len() implies sparse_slot(after, book, r, i, #[trigger] event[i]) by {
        let c = enc::field_at(i);
        assert(sparse_slot(before, old_book, r, i, event[i]));
        if i < after.len() && r.contains_key(after[i].0) {
            let k = choose|k: int| 0 <= k < before.len() && before[k].0 == after[i].0;
            assert(after[k].0 == after[i].0);
            assert(k == i);
            let v = r[after[i].0];
            let id = event[i];
            let rows = old_book[c.0 as int];
            let j = choose|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).0@ == v && rows[j].1 == id;
            assert(enc::encoded(old_book, value_equality(), c, rows[j].0, id));
            assert(enc::encoded(book, value_equality(), c, rows[j].0, id));
            lemma_constant_receipt(book, c, rows[j].0, id);
        }
    }
}

pub open spec fn numeric_test(p: FlatPair<u64>, id: nat, q: Seq<u64>, e: Seq<u64>) -> bool {
    portable::test_sem(p.tests@, id, q, e, enc::numeric_equality(), Some(0u64))
}

pub open spec fn numeric_tail(p: FlatPair<u64>, id: nat, q: Seq<u64>, w: Seq<Seq<u64>>) -> bool {
    portable::flat_lang(p.tests@, p.regexes@, id, q, w, enc::numeric_equality(), Some(0u64))
}

pub open spec fn numeric_head(p: FlatPair<u64>, q: Seq<u64>) -> bool {
    portable::head_matches(p.head@, q, enc::numeric_equality(), Some(0u64))
}

spec fn matches_slot(slot: FlatHead<u64>, actual: u64) -> bool {
    match slot { FlatHead::Any => true, FlatHead::Bind => actual != 0, FlatHead::Constant(x) => actual == x }
}

proof fn lemma_slot(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView, q: Seq<u64>,
    c: Component, f: FieldView, pattern: PatternView, slot: FlatHead<Value>, lowered: FlatHead<u64>)
    requires enc::maps_wf(book, value_equality(), value_domain()), record_encoded(fields, book, r, q),
        field_at_coord(fields, c, f), named::head_slot_represents(slot, pattern),
        enc::head_encoded(slot, lowered, c, book, value_equality()),
    ensures matches_slot(lowered, q[c.0 as int]) == (r.contains_key(f)
        && (pattern matches PatternView::Constant(v) ==> r[f] == v)),
{
    let i = c.0 as int;
    assert(enc::field_at(i) == c);
    assert(sparse_slot(fields, book, r, i, q[i]));
    if let (FlatHead::Constant(v), FlatHead::Constant(id)) = (slot, lowered) {
        lemma_constant_receipt(book, c, v, id);
        if r.contains_key(f) { lemma_receipt_equality(book, c, r[f], v@, q[i], id); }
    }
}

pub proof fn lemma_head_semantics(fields: RegistryView, book: enc::Codebook<Value>, head: HeadView,
    src: FlatPair<Value>, p: FlatPair<u64>, candidate: RecordView, q: Seq<u64>)
    requires named::head_represents(src.head@, head, fields), registry_wf(fields, src.head@.len()),
        book.len() == src.head@.len(), enc::lowering(src, p, book, value_equality()),
        enc::maps_wf(book, value_equality(), value_domain()), record_encoded(fields, book, candidate, q),
    ensures numeric_head(p, q) == dsl::head_matches(head, candidate),
{
    if numeric_head(p, q) {
        assert forall|j: int| 0 <= j < head.len() implies candidate.contains_key(head[j].0)
            && (head[j].1 matches PatternView::Constant(v) ==> candidate[head[j].0] == v) by {
            let i = choose|i: int| #[trigger] named::slot_for(src.head@, fields, i, head[j]);
            assert(matches_slot(p.head@[i], q[i]));
            lemma_slot(fields, book, candidate, q, enc::field_at(i), head[j].0, head[j].1, src.head@[i], p.head@[i]);
        }
    }
    if dsl::head_matches(head, candidate) {
        assert forall|i: int| 0 <= i < src.head@.len() implies matches_slot(p.head@[i], q[i]) by {
            if !(src.head@[i] is Any) {
                let j = choose|j: int| 0 <= j < head.len() && named::slot_for(src.head@, fields, i, head[j]);
                lemma_slot(fields, book, candidate, q, enc::field_at(i), head[j].0, head[j].1, src.head@[i], p.head@[i]);
            }
        }
    }
}

/// Only matching heads bind variables. In particular an equality cannot compare two absences.
proof fn lemma_operand(fields: RegistryView, book: enc::Codebook<Value>, head: HeadView, a: AtomView,
    src: FlatPair<Value>, p: FlatPair<u64>, id: nat, c: Component, t: FlatTerm<Value>, positive: bool,
    cand: RecordView, q: Seq<u64>, event: RecordView, e: Seq<u64>)
    requires enc::maps_wf(book, value_equality(), value_domain()), enc::lowering(src, p, book, value_equality()),
        record_encoded(fields, book, cand, q), record_encoded(fields, book, event, e),
        dsl::head_matches(head, cand), named::atom_term_represents(c, t, a, head, fields), id < src.tests@.len(),
        src.tests@[id as int] == (FlatTest::Atom { field: c, term: t, positive }),
    ensures numeric_test(p, id, q, e) == (positive == dsl::atom_sem(Comparison::Eq, a, head, cand, event)),
        dsl::resolve_pattern(a.pattern, head, a.field, cand) is Some,
        event.contains_key(a.field) == (e[c.0 as int] != 0),
{
    let k = c.0 as int;
    assert(enc::field_at(k) == c);
    assert(sparse_slot(fields, book, event, k, e[k]));
    assert(enc::test_encoded(src.tests@[id as int], p.tests@[id as int], book, value_equality()));
    match (t, p.tests@[id as int]) {
        (FlatTerm::Constant(v), FlatTest::Atom { term: FlatTerm::Constant(n), .. }) => {
            lemma_constant_receipt(book, c, v, n);
            if event.contains_key(a.field) { lemma_receipt_equality(book, c, event[a.field], v@, e[k], n); }
        },
        (FlatTerm::Variable(_), _) => {
            crate::verify::dsl::lemma_head_pattern_lookup(head, a.field);
            assert(cand.contains_key(a.field));
            assert(sparse_slot(fields, book, cand, k, q[k]));
            if event.contains_key(a.field) { lemma_receipt_equality(book, c, event[a.field], cand[a.field], e[k], q[k]); }
        },
        _ => {},
    }
}

pub proof fn lemma_test_semantics(fields: RegistryView, book: enc::Codebook<Value>, head: HeadView,
    src: FlatPair<Value>, p: FlatPair<u64>, id: nat, test: TestView,
    cand: RecordView, q: Seq<u64>, event: RecordView, e: Seq<u64>)
    requires enc::maps_wf(book, value_equality(), value_domain()), enc::lowering(src, p, book, value_equality()),
        record_encoded(fields, book, cand, q), record_encoded(fields, book, event, e), dsl::head_matches(head, cand),
        named::test_represents(src.tests@, id, test, head, fields),
    ensures numeric_test(p, id, q, e) == dsl::test_sem(test, head, cand, event),
    decreases test,
{
    reveal_with_fuel(named::test_represents, 1);
    reveal_with_fuel(portable::test_sem, 1);
    named::lemma_test_operands(src.tests@[id as int]);
    assert(enc::test_encoded(src.tests@[id as int], p.tests@[id as int], book, value_equality()));
    match test {
        TestView::Atom { comparison, pattern } => match comparison {
            Comparison::Eq => if let FlatTest::Atom { field, term, positive } = src.tests@[id as int] {
                lemma_operand(fields, book, head, pattern, src, p, id, field, term, positive, cand, q, event, e);
            },
            Comparison::Neq => if let FlatTest::And(ids) = src.tests@[id as int] {
                let cmp = ids@[0] as nat;
                let guard = ids@[1] as nat;
                if let FlatTest::Atom { field, term, positive } = src.tests@[cmp as int] {
                    lemma_operand(fields, book, head, pattern, src, p, cmp, field, term, positive, cand, q, event, e);
                    assert(enc::test_encoded(src.tests@[guard as int], p.tests@[guard as int], book, value_equality()));
                    assert(numeric_test(p, guard, q, e) == event.contains_key(pattern.field));
                    assert(numeric_test(p, id, q, e) == (numeric_test(p, cmp, q, e) && numeric_test(p, guard, q, e))) by {
                        if numeric_test(p, cmp, q, e) && numeric_test(p, guard, q, e) {
                            assert forall|i: int| #![trigger ids@[i]] 0 <= i < ids@.len() implies numeric_test(p, ids@[i] as nat, q, e) by {
                                assert(i == 0 || i == 1);
                            }
                        }
                    }
                }
            },
        },
        TestView::And(children) | TestView::Or(children) => {
            let ids = named::test_operands(src.tests@[id as int]);
            assert forall|i: int| #![trigger ids[i]] #![trigger children[i]] 0 <= i < children.len() implies
                numeric_test(p, ids[i] as nat, q, e) == dsl::test_sem(children[i], head, cand, event) by {
                lemma_test_semantics(fields, book, head, src, p, ids[i] as nat, children[i], cand, q, event, e);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_regex_semantics(fields: RegistryView, book: enc::Codebook<Value>, head: HeadView,
    src: FlatPair<Value>, p: FlatPair<u64>, id: nat, regex: RegexView,
    cand: RecordView, q: Seq<u64>, history: Seq<RecordView>, word: Seq<Seq<u64>>)
    requires enc::maps_wf(book, value_equality(), value_domain()), enc::lowering(src, p, book, value_equality()),
        record_encoded(fields, book, cand, q), word_encoded(fields, book, history, word), dsl::head_matches(head, cand),
        named::regex_represents(src.tests@, src.regexes@, id, regex, head, fields),
    ensures numeric_tail(p, id, q, word) == dsl::lang(regex, head, cand, history),
    decreases regex,
{
    reveal_with_fuel(named::regex_represents, 1);
    reveal_with_fuel(portable::flat_lang, 1);
    reveal_with_fuel(dsl::lang, 1);
    named::lemma_regex_operands(src.regexes@[id as int]);
    assert(enc::regex_same(src.regexes@[id as int], p.regexes@[id as int]));
    assert forall|i: int| 0 <= i < word.len() implies portable::event_wf(#[trigger] word[i], q.len()) by {
        assert(record_encoded(fields, book, history[i], word[i]));
    }
    let rel = record_relation(fields, book);
    match regex {
        RegexView::Test(test) => if let FlatRegex::Test(k) = src.regexes@[id as int] {
            if history.len() == 1 { lemma_test_semantics(fields, book, head, src, p, k as nat, test, cand, q, history[0], word[0]); }
        },
        RegexView::Union(cs) | RegexView::Intersect(cs) => {
            let ids = named::regex_operands(src.regexes@[id as int]);
            assert forall|i: int| #![trigger ids[i]] #![trigger cs[i]] 0 <= i < cs.len() implies
                numeric_tail(p, ids[i] as nat, q, word) == dsl::lang(cs[i], head, cand, history) by {
                lemma_regex_semantics(fields, book, head, src, p, ids[i] as nat, cs[i], cand, q, history, word);
            }
        },
        RegexView::Not(child) => if let FlatRegex::Complement(k) = src.regexes@[id as int] {
            lemma_regex_semantics(fields, book, head, src, p, k as nat, *child, cand, q, history, word);
        },
        RegexView::Concat(cs) => {
            let ids = named::regex_operands(src.regexes@[id as int]);
            let left = |i: int, h: Seq<RecordView>| dsl::lang(cs[i], head, cand, h);
            let right = |i: int, w: Seq<Seq<u64>>| numeric_tail(p, ids[i] as nat, q, w);
            assert forall|i: int, h: Seq<RecordView>, w: Seq<Seq<u64>>| 0 <= i < cs.len()
                && #[trigger] enc::pointwise(h, w, rel) implies (#[trigger] left(i, h) == right(i, w)) by {
                lemma_regex_semantics(fields, book, head, src, p, ids[i] as nat, cs[i], cand, q, h, w);
            }
            enc::lemma_partition_language(history, word, rel, Some(cs.len()), left, right);
            assert(dsl::lang(regex, head, cand, history) == enc::partitioned(history, Some(cs.len()), left));
            assert(numeric_tail(p, id, q, word) == enc::partitioned(word, Some(cs.len()), right));
        },
        RegexView::Star(child) => if let FlatRegex::Star(k) = src.regexes@[id as int] {
            let left = |_: int, h: Seq<RecordView>| dsl::lang(*child, head, cand, h);
            let right = |_: int, w: Seq<Seq<u64>>| numeric_tail(p, k as nat, q, w);
            assert forall|i: int, h: Seq<RecordView>, w: Seq<Seq<u64>>| 0 <= i
                && #[trigger] enc::pointwise(h, w, rel) implies (#[trigger] left(i, h) == right(i, w)) by {
                lemma_regex_semantics(fields, book, head, src, p, k as nat, *child, cand, q, h, w);
            }
            enc::lemma_partition_language(history, word, rel, None, left, right);
        },
        _ => {},
    }
}

/// A successful front end retains the compiler's structural output and the encoder's receipts.
pub open spec fn compiled(rule: Rule, p: FlatPair<u64>, fields: RegistryView, book: enc::Codebook<Value>) -> bool {
    exists|flat: FlatRule<Value>| #[trigger] named::flattened(rule, flat, fields)
        && enc::lowering(flat.source, p, book, value_equality())
}

pub proof fn flattening_preserves_semantics(rule: Rule, p: FlatPair<u64>, old_fields: RegistryView,
    old_book: enc::Codebook<Value>, fields: RegistryView, book: enc::Codebook<Value>,
    cand: RecordView, q: Seq<u64>, history: Seq<RecordView>, word: Seq<Seq<u64>>)
    requires compiled(rule, p, old_fields, old_book), registry_extends(old_fields, fields),
        registry_wf(old_fields, p.head@.len()), registry_wf(fields, p.head@.len()),
        enc::extends(old_book, book, value_equality()), enc::maps_wf(book, value_equality(), value_domain()),
        book.len() == p.head@.len(), record_encoded(fields, book, cand, q), word_encoded(fields, book, history, word),
    ensures portable::structural_wf(p), numeric_head(p, q) == dsl::head_matches(rule@.head, cand),
        dsl::rule_evaluation_view(rule@, cand, history) == if numeric_head(p, q) {
            Some(numeric_tail(p, p.root as nat, q, word)) } else { None },
{
    let flat = choose|flat: FlatRule<Value>| #[trigger] named::flattened(rule, flat, old_fields)
        && enc::lowering(flat.source, p, old_book, value_equality());
    named::lemma_flattened_extension(rule, flat, old_fields, fields);
    enc::lemma_lowering_extends(flat.source, p, old_book, book, value_equality());
    enc::lemma_topology_wf(flat.source, p);
    lemma_head_semantics(fields, book, rule@.head, flat.source, p, cand, q);
    if numeric_head(p, q) {
        lemma_regex_semantics(fields, book, rule@.head, flat.source, p, p.root as nat, rule@.tail, cand, q, history, word);
    }
}

/// Expand the portable DAG into the independent tree language used by `pair_lang`.
pub open spec fn kernel_head(p: FlatPair<u64>) -> kernel::Head { p.head@.map_values(|h: FlatHead<u64>| h@) }

pub open spec fn kernel_test(p: FlatPair<u64>, id: nat) -> kernel::SrcTest
    decreases id,
{
    if id >= p.tests@.len() { kernel::SrcTest::Bool(false) } else { match p.tests@[id as int] {
        FlatTest::Bool(b) => kernel::SrcTest::Bool(b),
        FlatTest::Atom { field, term, positive } => {
            let t = match term { FlatTerm::Constant(v) => kernel::Term::Constant(v as nat),
                FlatTerm::Variable(c) => kernel::Term::Variable(c), FlatTerm::Absent => kernel::Term::Absent };
            if positive { kernel::SrcTest::Eq(field, t) } else { kernel::SrcTest::Neq(field, t) }
        },
        FlatTest::And(ids) | FlatTest::Or(ids) => {
            let children = ids@.map_values(|k: u32| if k < id { kernel_test(p, k as nat) } else { kernel::SrcTest::Bool(false) });
            if p.tests@[id as int] is And { kernel::SrcTest::And(children) } else { kernel::SrcTest::Or(children) }
        },
    }}
}

pub open spec fn kernel_regex(p: FlatPair<u64>, id: nat) -> kernel::Regex<kernel::SrcTest>
    decreases id,
{
    if id >= p.regexes@.len() { kernel::Regex::Empty } else { match p.regexes@[id as int] {
        FlatRegex::Empty => kernel::Regex::Empty, FlatRegex::All => kernel::Regex::All,
        FlatRegex::Epsilon => kernel::Regex::Epsilon, FlatRegex::Test(k) => kernel::Regex::Test(kernel_test(p, k as nat)),
        FlatRegex::Union(ids) | FlatRegex::Concat(ids) | FlatRegex::Intersect(ids) => {
            let children = ids@.map_values(|k: u32| if k < id { kernel_regex(p, k as nat) } else { kernel::Regex::Empty });
            if p.regexes@[id as int] is Union { kernel::Regex::Union(children) }
            else if p.regexes@[id as int] is Concat { kernel::Regex::Concat(children) } else { kernel::Regex::Intersect(children) }
        },
        FlatRegex::Star(k) | FlatRegex::Complement(k) => {
            let child = Box::new(if k < id { kernel_regex(p, k as nat) } else { kernel::Regex::Empty });
            if p.regexes@[id as int] is Star { kernel::Regex::Star(child) } else { kernel::Regex::Not(child) }
        },
    }}
}

proof fn lemma_kernel_head(p: FlatPair<u64>, q: Seq<u64>, request: kernel::EventView)
    requires portable::structural_wf(p), enc::event_representation(q, request),
    ensures numeric_head(p, q) == kernel::head_match(kernel_head(p), request, kernel::head_bindings(kernel_head(p), request)),
        numeric_head(p, q) == exists|theta: kernel::Subst| kernel::head_match(kernel_head(p), request, theta),
{
    let head = kernel_head(p);
    let b = kernel::head_bindings(head, request);
    if numeric_head(p, q) {
        assert forall|i: int| 0 <= i < head.len() implies kernel::head_field_match(head[i], request[i], b[i]) by {
            assert(matches_slot(p.head@[i], q[i]));
            assert(request[i] == q[i] as nat);
        }
        assert(kernel::head_match(head, request, b));
    }
    if exists|theta: kernel::Subst| kernel::head_match(head, request, theta) {
        let theta = choose|theta: kernel::Subst| kernel::head_match(head, request, theta);
        assert forall|i: int| 0 <= i < head.len() implies matches_slot(p.head@[i], q[i]) by {
            assert(kernel::head_field_match(head[i], request[i], theta[i]));
            assert(request[i] == q[i] as nat);
        }
    }
}

proof fn lemma_kernel_test(p: FlatPair<u64>, id: nat, q: Seq<u64>, request: kernel::EventView,
    e: Seq<u64>, event: kernel::EventView, theta: kernel::Subst)
    requires portable::structural_wf(p), id < p.tests@.len(), kernel::head_match(kernel_head(p), request, theta),
        enc::event_representation(q, request), enc::event_representation(e, event), e.len() == q.len(),
    ensures numeric_test(p, id, q, e) == kernel::src_test_holds(theta, kernel_test(p, id), event),
    decreases id,
{
    assert(portable::test_wf(p.head@, p.tests@[id as int], id));
    let agrees = numeric_test(p, id, q, e) == kernel::src_test_holds(theta, kernel_test(p, id), event);
    match p.tests@[id as int] {
        FlatTest::Atom { field, term, .. } => {
            let i = field.0 as int;
            assert(e[i] as nat == event[i]);
            if term is Variable {
                assert(kernel::head_field_match(kernel_head(p)[i], request[i], theta[i]));
                assert(q[i] as nat == theta[i]);
            }
            assert(agrees);
        },
        FlatTest::And(ids) | FlatTest::Or(ids) => {
            let children = match kernel_test(p, id) { kernel::SrcTest::And(cs) | kernel::SrcTest::Or(cs) => cs, _ => arbitrary() };
            assert(children.len() == ids@.len());
            assert forall|i: int| #![trigger children[i]] #![trigger ids@[i]] 0 <= i < ids@.len() implies
                portable::test_sem(p.tests@, ids@[i] as nat, q, e, enc::numeric_equality(), Some(0u64))
                    == kernel::src_test_holds(theta, children[i], event) by {
                assert(children[i] == kernel_test(p, ids@[i] as nat));
                lemma_kernel_test(p, ids@[i] as nat, q, request, e, event, theta);
            }
            assert(agrees);
        },
        _ => {},
    }
}

spec fn kernel_sem(theta: kernel::Subst) -> spec_fn(kernel::SrcTest, kernel::EventView) -> bool {
    |t: kernel::SrcTest, e: kernel::EventView| kernel::src_test_holds(theta, t, e)
}

spec fn slot_relation(n: nat) -> spec_fn(Seq<u64>, kernel::EventView) -> bool {
    |slots: Seq<u64>, event: kernel::EventView| slots.len() == n && enc::event_representation(slots, event)
}

proof fn lemma_kernel_lang(p: FlatPair<u64>, id: nat, q: Seq<u64>, request: kernel::EventView,
    w: Seq<Seq<u64>>, history: Seq<kernel::EventView>, theta: kernel::Subst)
    requires portable::structural_wf(p), id < p.regexes@.len(), kernel::head_match(kernel_head(p), request, theta),
        enc::event_representation(q, request), enc::pointwise(w, history, slot_relation(q.len())),
    ensures numeric_tail(p, id, q, w) == kernel::numeric_lang(kernel_sem(theta), kernel_regex(p, id), history),
    decreases id,
{
    let sem = kernel_sem(theta);
    let rel = slot_relation(q.len());
    let agrees = numeric_tail(p, id, q, w) == kernel::numeric_lang(sem, kernel_regex(p, id), history);
    assert(portable::regex_wf(p.regexes@[id as int], id, p.tests@.len()));
    assert forall|i: int| 0 <= i < w.len() implies portable::event_wf(#[trigger] w[i], q.len()) by {
        assert(rel(w[i], history[i]));
    }
    match p.regexes@[id as int] {
        FlatRegex::Test(k) => if w.len() == 1 { lemma_kernel_test(p, k as nat, q, request, w[0], history[0], theta); },
        FlatRegex::Complement(k) => lemma_kernel_lang(p, k as nat, q, request, w, history, theta),
        FlatRegex::Union(ids) | FlatRegex::Intersect(ids) => {
            let children = match kernel_regex(p, id) { kernel::Regex::Union(cs) | kernel::Regex::Intersect(cs) => cs, _ => arbitrary() };
            assert(children.len() == ids@.len());
            assert forall|i: int| #![trigger children[i]] #![trigger ids@[i]] 0 <= i < ids@.len() implies
                portable::flat_lang(p.tests@, p.regexes@, ids@[i] as nat, q, w, enc::numeric_equality(), Some(0u64))
                    == kernel::numeric_lang(sem, children[i], history) by {
                assert(children[i] == kernel_regex(p, ids@[i] as nat));
                lemma_kernel_lang(p, ids@[i] as nat, q, request, w, history, theta);
            }
            assert(agrees);
        },
        FlatRegex::Concat(ids) => {
            let left = |i: int, x: Seq<Seq<u64>>| numeric_tail(p, ids@[i] as nat, q, x);
            let right = |i: int, y: Seq<kernel::EventView>| kernel::numeric_lang(sem, kernel_regex(p, ids@[i] as nat), y);
            assert forall|i: int, x: Seq<Seq<u64>>, y: Seq<kernel::EventView>| 0 <= i < ids@.len()
                && #[trigger] enc::pointwise(x, y, rel) implies (#[trigger] left(i, x) == right(i, y)) by {
                lemma_kernel_lang(p, ids@[i] as nat, q, request, x, y, theta);
            }
            enc::lemma_partition_language(w, history, rel, Some(ids@.len()), left, right);
            assert(numeric_tail(p, id, q, w) == enc::partitioned(w, Some(ids@.len()), left));
            assert(kernel::numeric_lang(sem, kernel_regex(p, id), history) == enc::partitioned(history, Some(ids@.len()), right));
        },
        FlatRegex::Star(k) => {
            let left = |_: int, x: Seq<Seq<u64>>| numeric_tail(p, k as nat, q, x);
            let right = |_: int, y: Seq<kernel::EventView>| kernel::numeric_lang(sem, kernel_regex(p, k as nat), y);
            assert forall|i: int, x: Seq<Seq<u64>>, y: Seq<kernel::EventView>| 0 <= i
                && #[trigger] enc::pointwise(x, y, rel) implies (#[trigger] left(i, x) == right(i, y)) by {
                lemma_kernel_lang(p, k as nat, q, request, x, y, theta);
            }
            enc::lemma_partition_language(w, history, rel, None, left, right);
            assert(agrees);
        },
        _ => {},
    }
}

/// Complete decision, distinguishing head mismatch from a matching head with a false tail.
pub proof fn rule_evaluation_pair_lang(rule: Rule, p: FlatPair<u64>, old_fields: RegistryView,
    old_book: enc::Codebook<Value>, fields: RegistryView, book: enc::Codebook<Value>,
    candidate: Record, q: Seq<u64>, records: Seq<Record>, word: Seq<Seq<u64>>,
    request: kernel::EventView, history: Seq<kernel::EventView>)
    requires compiled(rule, p, old_fields, old_book), registry_extends(old_fields, fields),
        registry_wf(old_fields, p.head@.len()), registry_wf(fields, p.head@.len()),
        enc::extends(old_book, book, value_equality()), enc::maps_wf(book, value_equality(), value_domain()),
        book.len() == p.head@.len(), record_encoded(fields, book, candidate@, q), word_encoded(fields, book, dsl::history_view(records), word),
        enc::event_representation(q, request), enc::word_representation(word, history),
    ensures dsl::rule_evaluation(rule@, candidate, records) == if numeric_head(p, q) {
            Some(numeric_tail(p, p.root as nat, q, word)) } else { None },
        dsl::rule_evaluation(rule@, candidate, records) == if kernel::head_match(kernel_head(p), request, kernel::head_bindings(kernel_head(p), request)) {
            Some(kernel::pair_lang(kernel_head(p), kernel_regex(p, p.root as nat), request, history)) } else { None },
        (dsl::rule_evaluation(rule@, candidate, records) == Some(true)) == kernel::pair_lang(kernel_head(p), kernel_regex(p, p.root as nat), request, history),
{
    let views = dsl::history_view(records);
    flattening_preserves_semantics(rule, p, old_fields, old_book, fields, book, candidate@, q, views, word);
    let h = kernel_head(p);
    let t = kernel_regex(p, p.root as nat);
    let theta = kernel::head_bindings(h, request);
    lemma_kernel_head(p, q, request);
    if numeric_head(p, q) {
        assert forall|i: int| 0 <= i < word.len() implies slot_relation(q.len())(word[i], history[i]) by {
            assert(record_encoded(fields, book, views[i], word[i]));
            assert(enc::event_representation(word[i], history[i]));
        }
        lemma_kernel_lang(p, p.root as nat, q, request, word, history, theta);
        kernel::lemma_pair_lang_substitutions(h, t, request, history, theta);
    }
}

pub proof fn lemma_word_extends(before: RegistryView, after: RegistryView, old_book: enc::Codebook<Value>,
    book: enc::Codebook<Value>, h: Seq<RecordView>, word: Seq<Seq<u64>>)
    requires registry_wf(before, book.len()), registry_wf(after, book.len()), registry_extends(before, after),
        old_book.len() == book.len(), enc::extends(old_book, book, value_equality()),
        word_encoded(before, old_book, h, word),
    ensures word_encoded(after, book, h, word),
{
    assert forall|i: int| 0 <= i < h.len() implies record_encoded(after, book, h[i], word[i]) by {
        lemma_record_extends(before, after, old_book, book, h[i], word[i]);
    }
}

/// A client of the executable passes: neither their structural output nor their semantics
/// is a precondition. `rule_evaluation_pair_lang` consumes this receipt at decision time.
pub fn flattening_client<R: crate::compile::FieldResolver, M: crate::compile::FlatEncoder<Value>, L: crate::limits::Limits>(
    rule: &Rule, resolver: &mut R, encoder: &mut M, limits: &mut L, world: &mut crate::observation::ObservationWorld)
    -> (result: Result<FlatPair<u64>, crate::errors::CompileError>)
    requires registry_wf(old(resolver).fields(), old(resolver).capacity_spec()), old(encoder).state_wf(),
        old(encoder).maps().len() == old(resolver).capacity_spec(),
        crate::compile::encoder_wf::<Value, M>(*old(encoder)), M::equality() == value_equality(), M::domain() == value_domain(),
        old(encoder).errors_are_resource(),
    ensures result matches Ok(p) ==> compiled(*rule, p, final(resolver).fields(), final(encoder).maps())
        && registry_wf(final(resolver).fields(), p.head@.len()) && portable::structural_wf(p)
        && dsl::rule_wf(rule@) && ty_le(dsl::rule_ty(rule@), crate::compile::registry_ty(final(resolver).fields())),
        named::registry_from(old(resolver).fields(), final(resolver).fields(), rule@),
        result matches Err(e) ==> named::compile_error(e, rule@, old(resolver).fields(), old(resolver).capacity_spec()),
        crate::compile::encoder_wf::<Value, M>(*final(encoder)),
        enc::extends(old(encoder).maps(), final(encoder).maps(), value_equality()),
        kernel::no_invariant_compile_failure(result),
        dsl::head_scoped(rule@.head) && dsl::regex_scoped(rule@.tail, rule@.head) ==>
            !(result matches Err(crate::errors::CompileError::VariableFieldConflict { .. }))
                && !(result matches Err(crate::errors::CompileError::UnboundVariable { .. })),
{
    let flat = crate::flatten::flatten_rule(rule, resolver, limits, world)?;
    proof { assert(enc::constants_in_domain(flat.source, M::domain())); }
    let p = crate::compile::lower_flat(&flat.source, encoder, limits, world)?;
    proof { assert(named::flattened(*rule, flat, resolver.fields())); }
    Ok(p)
}

} // verus!

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use crate::number::Number;
use crate::value::{Array, Object, Set as ValueSet, Value};
use super::value_specs::*;
use vstd::float::FloatBitsProperties;
use vstd::std_specs::convert::{FromSpec, FromSpecImpl};
use vstd::std_specs::iter::IteratorSpec;

broadcast use super::rc_assumptions::axiom_make_mut_clone;

impl IntoValueView for bool {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Bool(self)
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for String {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::String(self@)
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for &str {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::String(self@)
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for u128 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for i128 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for u64 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for i64 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for u32 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for i32 {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for f64 {
    open spec fn into_value_view(self) -> ValueView {
        if self.is_finite_spec() {
            ValueView::Number(crate::verify::number_specs::NumberView::Float(self))
        } else {
            ValueView::Null
        }
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for usize {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(crate::verify::number_specs::NumberView::Integer(self as int))
    }

    fn into_value(self) -> Value { Value::from(self) }
}

impl IntoValueView for Number {
    open spec fn into_value_view(self) -> ValueView {
        ValueView::Number(self@)
    }

    fn into_value(self) -> Value { Value::from(self) }
}

// Exercise the verified conversion bridge for generic callers, including types
// whose allocated representation cannot satisfy concrete FromSpec equality.
fn from_with_view<T: IntoValueView>(value: T) -> (result: Value)
    ensures
        result@ == value.into_value_view(),
{
    value.into_value()
}

pub struct CloneToZero {
    pub value: u64,
}

impl Clone for CloneToZero {
    fn clone(&self) -> (result: Self)
        ensures
            result.value == 0,
    {
        Self { value: 0 }
    }
}

fn make_mut_clone_contract_regression(original: u64, replacement: u64) {
    let mut value = crate::Rc::new(CloneToZero { value: original });
    let mutable = crate::Rc::make_mut(&mut value);
    assert(mutable.value == original || mutable.value == 0);
    mutable.value = replacement;
    assert(value.value == replacement);
}

fn array_access_and_conversion_contract_regression(value: Value) {
    let ghost view = value@;
    let mut array = crate::value::Array::new();
    let first = array.first();
    assert(first is None);
    let last = array.last();
    assert(last is None);
    array.push(value);
    let mut other = crate::value::Array::new();
    other.push(Value::Undefined);
    array.append(&mut other);
    assert(other@.len() == 0);
    let first = array.first();
    assert(first matches Some(value) && value@ == view);
    let last = array.last();
    assert(last matches Some(value) && value@ == ValueView::Undefined);

    let snapshot = array.to_vec();
    array.extend_from_slice(snapshot.as_slice());
    let ghost expected = seq![view, ValueView::Undefined, view, ValueView::Undefined];
    assert(array@ == expected);
    let iterator = array.iter();
    assert(iterator@ == expected);
    let moved = array.into_vec();
    assert(moved@.map(|i: int, value: Value| value@) == expected);
    other.push(Value::Undefined);
    let elements = other.as_slice();
    let ghost before_retain = elements@;
    other.retain(|_value: &Value| false);
    let remaining = other.as_slice();
    assert(exists|keep: Seq<bool>|
        keep.len() == before_retain.len()
            && remaining@ == before_retain.filter_index(
                |i: int| 0 <= i < keep.len() && keep[i],
            ));
    other.push(Value::Null);
    other.clear();
    assert(other@.len() == 0);

    let mut values = alloc::vec::Vec::new();
    values.push(Value::Bool(true));
    let ghost source = values;
    other.extend(values);
    assert(exists|initial: alloc::vec::IntoIter<Value>|
        call_ensures(
            <alloc::vec::Vec<Value> as IntoIterator>::into_iter, (source,), initial,
        ));
}

fn array_cursor_contract_regression(value: Value) {
    let ghost view = value@;
    let mut array = crate::value::Array::new();
    array.push(value);
    array.push(Value::Undefined);
    let mut cursor = array.cursor();
    let first = array.next(&mut cursor);
    assert(first matches Some(value) && value@ == view);
    let last = array.next(&mut cursor);
    assert(last matches Some(value) && value@ == ValueView::Undefined);
    let missing = array.next(&mut cursor);
    assert(missing is None);
    let ghost exhausted = cursor@;
    let missing = array.next(&mut cursor);
    assert(missing is None);
    assert(cursor@ == exhausted);
    array.clear();
    let missing = array.next(&mut cursor);
    assert(missing is None);
    assert(cursor@ == exhausted);
}

fn array_get_mut_contract_regression(original: Value, replacement: Value, index: usize) {
    let mut array = crate::value::Array::new();
    array.push(Value::Null);
    array.push(original);
    array.push(Value::Undefined);
    let ghost before = array@;
    let ghost replacement_view = replacement@;
    match array.get_mut(index) {
        Some(value) => {
            assert(index < before.len());
            assert(value@ == before[index as int]);
            *value = replacement;
        },
        None => {
            assert(index >= before.len());
        },
    }
    assert(array@ == if index < before.len() {
        before.update(index as int, replacement_view)
    } else {
        before
    });

    let mut empty = crate::value::Array::new();
    let missing = empty.get_mut(index);
    assert(missing is None);
    assert(empty@.len() == 0);
}

fn array_mutable_iteration_contract_regression(original: Value, replacement: Value) {
    let ghost original_view = original@;
    let ghost replacement_view = replacement@;
    let mut array = crate::value::Array::new();
    array.push(Value::Null);
    array.push(original);
    array.push(Value::Undefined);
    {
        let mut iter = array.iter_mut();
        let first = iter.next();
        assert(first matches Some(value) && value@ == ValueView::Null);
        if let Some(value) = first {
            *value = Value::Bool(false);
        }
        let second = iter.next();
        assert(second matches Some(value) && value@ == original_view);
        if let Some(value) = second {
            *value = replacement;
        }
        let third = iter.next();
        assert(third matches Some(value) && value@ == ValueView::Undefined);
        let missing = iter.next();
        assert(missing is None);
        let missing = iter.next();
        assert(missing is None);
    }
    assert(array@ == seq![ValueView::Bool(false), replacement_view, ValueView::Undefined]);

    let mut empty = crate::value::Array::new();
    {
        let mut iter = empty.iter_mut();
        assert(iter.remaining().len() == 0);
        let missing = iter.next();
        assert(missing is None);
    }
    assert(empty@.len() == 0);
}

fn array_reverse_contract_regression(mut array: crate::value::Array) {
    let ghost before = array@;
    array.reverse();
    assert(array@ == before.reverse());
    array.reverse();
    assert(array@ =~= before);

    let mut empty = crate::value::Array::new();
    empty.reverse();
    assert(empty@.len() == 0);
}

fn array_sort_contract_regression(mut array: crate::value::Array) {
    let ghost before = array@;
    let ghost before_elements = array.elements();
    array.sort();
    assert(array@.len() == before.len());
    assert(array.elements().to_multiset() == before_elements.to_multiset());
    assert(array@.to_multiset() == before.to_multiset());
    assert(array@.len() >= 2 ==> super::value_cmp::value_cmp(array@[0], array@[1])
        != core::cmp::Ordering::Greater);

    let mut empty = crate::value::Array::new();
    empty.sort();
    assert(empty@.len() == 0);
}

fn nested_container_view_regression(value: Value) -> (result: Value)
    ensures
        result@ == ValueView::Object(Set::empty().insert((
            ValueView::Null,
            ValueView::Set(Set::empty().insert(ValueView::Array(seq![value@]))),
        ))),
{
    let mut array = crate::value::Array::new();
    array.push(value);
    let array_value = array.into_value();
    assert(array_value@ == ValueView::Array(seq![value@]));

    let mut set = crate::value::Set::new();
    assert(!set_contains(set@, array_value@));
    set.insert(array_value);
    let set_value = set.into_value();
    assert(set_value@ == ValueView::Set(
        Set::empty().insert(ValueView::Array(seq![value@])),
    ));

    let mut object = crate::value::Object::new();
    assert(object_entry(object@, ValueView::Null) is None);
    object.insert(Value::Null, set_value);
    assert(object@ == Set::empty().insert((ValueView::Null, set_value@)));
    object.into_value()
}

fn set_equal_key_regression(stored: Value, query: Value, lookup: &Value)
    requires
        values_equal(stored@, query@),
        lookup@ == query@,
{
    let ghost original = stored@;
    let mut set = crate::value::Set::new();
    assert(!set_contains(set@, original));
    set.insert(stored);
    assert(set@ == Set::empty().insert(original));
    let ghost before = set@;
    assert(set@.contains(original));
    assert(set_contains(set@, query@));
    let inserted = set.insert(query);
    assert(!inserted);
    assert(set@ == before);
    let found = set.get(lookup);
    assert(found matches Some(value) && value@ == original);
    let removed = set.remove(lookup);
    assert(removed);
    assert(!set_contains(set@, query@));
}

fn object_equal_key_regression(
    key: Value,
    query: Value,
    lookup: &Value,
    first: Value,
    second: Value,
)
    requires
        values_equal(key@, query@),
        lookup@ == query@,
{
    let ghost stored_key = key@;
    let ghost first_view = first@;
    let ghost second_view = second@;
    let mut object = crate::value::Object::new();
    assert(object_entry(object@, stored_key) is None);
    object.insert(key, first);
    assert(object@ == Set::empty().insert((stored_key, first_view)));
    assert(object@.contains((stored_key, first_view)));
    assert(object_entry(object@, query@) == Some((stored_key, first_view)));
    let previous = object.insert(query, second);
    assert(previous matches Some(value) && value@ == first_view);
    assert(object@ == Set::empty().insert((stored_key, second_view)));
    assert(values_equal(stored_key, lookup@));
    assert(object@.contains((stored_key, second_view)));
    assert(object_entry(object@, lookup@) == Some((stored_key, second_view)));
    let slot = object.get_mut(lookup);
    assert(slot matches Some(_));
    if let Some(value) = slot {
        *value = Value::Undefined;
    }
    assert(object@ == Set::empty().insert((stored_key, ValueView::Undefined)));
    assert(object@.contains((stored_key, ValueView::Undefined)));
    assert(object_entry(object@, lookup@)
        == Some((stored_key, ValueView::Undefined)));
    let removed = object.remove(lookup);
    assert(removed matches Some(value)
        && value@ == ValueView::Undefined);
    assert(object@ == Set::empty());
}

proof fn lemma_number_key_equality(
    lhs: crate::verify::number_specs::NumberView,
    rhs: crate::verify::number_specs::NumberView,
)
    requires
        lhs.eq_values(rhs),
    ensures
        values_equal(ValueView::Number(lhs), ValueView::Number(rhs)),
{
}

proof fn lemma_array_key_equality(lhs: ValueView, rhs: ValueView)
    requires
        values_equal(lhs, rhs),
    ensures
        values_equal(
            ValueView::Array(seq![lhs]),
            ValueView::Array(seq![rhs]),
        ),
{
}

impl FromSpecImpl<bool> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: bool) -> Value {
        Value::Bool(value)
    }
}

// Rc-backed strings have exact semantic contracts on their executable From
// implementations, but their allocated concrete identity cannot be honestly
// selected by FromSpec's required concrete equality.
impl FromSpecImpl<String> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: String) -> Value;
}

impl FromSpecImpl<&str> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: &str) -> Value;
}

// Verus models Rc::new as the identity in specifications, so these container
// conversions can name their concrete results.
impl FromSpecImpl<Array> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: Array) -> Value {
        Value::Array(crate::Rc::new(value))
    }
}

impl FromSpecImpl<ValueSet> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: ValueSet) -> Value {
        Value::Set(crate::Rc::new(value))
    }
}

impl FromSpecImpl<Vec<Value>> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: Vec<Value>) -> Value {
        Value::Array(crate::Rc::new(<Array as FromSpec<Vec<Value>>>::from_spec(value)))
    }
}

// Object conversion freezes storage, and Set/Object construction from BTrees is
// trusted; those steps have view-only contracts. These From methods still have
// exact ValueView postconditions, but FromSpec cannot name their concrete results.
impl FromSpecImpl<Object> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: Object) -> Value;
}

impl FromSpecImpl<BTreeSet<Value>> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: BTreeSet<Value>) -> Value;
}

impl FromSpecImpl<BTreeMap<Value, Value>> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: BTreeMap<Value, Value>) -> Value;
}

// Values outside the primitive 64-bit ranges allocate a BigInt. The executable
// From methods still have exact ValueView postconditions, but concrete FromSpec
// equality is unavailable for that allocation-backed representation.
impl FromSpecImpl<u128> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: u128) -> Value;
}

impl FromSpecImpl<i128> for Value {
    open spec fn obeys_from_spec() -> bool { false }

    uninterp spec fn from_spec(value: i128) -> Value;
}

impl FromSpecImpl<u64> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: u64) -> Value {
        Value::Number(Number::UInt(value))
    }
}

impl FromSpecImpl<i64> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: i64) -> Value {
        Value::Number(Number::Int(value))
    }
}

impl FromSpecImpl<u32> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: u32) -> Value {
        Value::Number(Number::UInt(value as u64))
    }
}

impl FromSpecImpl<i32> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: i32) -> Value {
        Value::Number(Number::Int(value as i64))
    }
}

impl FromSpecImpl<f64> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: f64) -> Value {
        if value.is_finite_spec() {
            Value::Number(Number::Float(value))
        } else {
            Value::Null
        }
    }
}

impl FromSpecImpl<usize> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: usize) -> Value {
        Value::Number(Number::UInt(value as u64))
    }
}

impl FromSpecImpl<Number> for Value {
    open spec fn obeys_from_spec() -> bool { true }

    open spec fn from_spec(value: Number) -> Value {
        Value::Number(value)
    }
}

impl View for Value {
    type V = ValueView;

    open(crate) spec fn view(&self) -> ValueView {
        value_view(*self)
    }
}

} // verus!

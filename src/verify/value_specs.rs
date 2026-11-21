// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use crate::value::{Array, Object, Set as ValueSet, Value};
use super::f64_assumptions::spec_f64_fract;
use super::number_specs::NumberView;
use vstd::float::*;
use vstd::std_specs::cmp::PartialEqSpec;

pub type ArrayView = Seq<ValueView>;
pub type SetView = Set<ValueView>;
pub type ObjectView = Set<(ValueView, ValueView)>;

// Views preserve number representations for conversions. Ordered-container
// lookup instead uses numeric equality, recursively through structured keys.
pub open spec fn values_equal(
    lhs: ValueView,
    rhs: ValueView,
) -> bool
    decreases lhs,
{
    if lhs == rhs {
        true
    } else {
        match (lhs, rhs) {
            (ValueView::Null, ValueView::Null)
            | (ValueView::Undefined, ValueView::Undefined) => true,
            (ValueView::Bool(a), ValueView::Bool(b)) => a == b,
            (ValueView::Number(a), ValueView::Number(b)) => a.eq_values(b),
            (ValueView::String(a), ValueView::String(b)) => a == b,
            (ValueView::Array(a), ValueView::Array(b)) => {
                &&& a.len() == b.len()
                &&& forall|i: int| #![trigger a[i]] #![trigger b[i]] 0 <= i < a.len() ==>
                    values_equal(a[i], b[i])
            },
            (ValueView::Set(a), ValueView::Set(b)) => {
                &&& forall|x| a.contains(x) ==> exists|y| #[trigger] b.contains(y)
                    && values_equal(x, y)
                &&& forall|y| b.contains(y) ==> exists|x| #[trigger] a.contains(x)
                    && values_equal(x, y)
            },
            (ValueView::Object(a), ValueView::Object(b)) => {
                &&& forall|x: (ValueView, ValueView)| a.contains(x) ==>
                    exists|y: (ValueView, ValueView)| #[trigger] b.contains(y)
                        && values_equal(x.0, y.0)
                        && values_equal(x.1, y.1)
                &&& forall|y: (ValueView, ValueView)| b.contains(y) ==>
                    exists|x: (ValueView, ValueView)| #[trigger] a.contains(x)
                        && values_equal(x.0, y.0)
                        && values_equal(x.1, y.1)
            },
            _ => false,
        }
    }
}

pub open spec fn set_contains(set: SetView, value: ValueView) -> bool {
    exists|stored: ValueView| {
        #[trigger] set.contains(stored) && values_equal(stored, value)
    }
}

pub open spec fn set_get(
    set: SetView,
    value: ValueView,
) -> Option<ValueView> {
    if set_contains(set, value) {
        Some(choose|stored: ValueView| {
            #[trigger] set.contains(stored) && values_equal(stored, value)
        })
    } else {
        None
    }
}

pub open spec fn set_insert(set: SetView, value: ValueView) -> SetView {
    if set_contains(set, value) { set } else { set.insert(value) }
}

pub open spec fn set_remove(set: SetView, value: ValueView) -> SetView {
    set.filter(|stored: ValueView| !values_equal(stored, value))
}

/// Representation-independent result view for `Value::from`.
///
/// Unlike vstd's `FromSpecImpl`, this does not require concrete equality, so it
/// also models allocation-backed conversions such as strings and large integers.
/// `into_value` is the verified bridge for generic conversion callers.
pub trait IntoValueView: Sized {
    spec fn into_value_view(self) -> ValueView;

    fn into_value(self) -> (result: Value)
        ensures
            result@ == self.into_value_view(),
    ;
}

pub open spec fn object_entry(
    object: ObjectView,
    key: ValueView,
) -> Option<(ValueView, ValueView)> {
    if exists|entry: (ValueView, ValueView)| {
        #[trigger] object.contains(entry) && values_equal(entry.0, key)
    } {
        Some(
            choose|entry: (ValueView, ValueView)| {
                #[trigger] object.contains(entry) && values_equal(entry.0, key)
            },
        )
    } else {
        None
    }
}

pub open spec fn object_value(
    object: ObjectView,
    key: ValueView,
) -> Option<ValueView> {
    match object_entry(object, key) {
        Some(entry) => Some(entry.1),
        None => None,
    }
}

pub open spec fn object_insert(
    object: ObjectView,
    key: ValueView,
    value: ValueView,
) -> ObjectView {
    let stored_key = match object_entry(object, key) {
        Some(entry) => entry.0,
        None => key,
    };
    object_remove(object, key).insert((stored_key, value))
}

pub open spec fn object_remove(
    object: ObjectView,
    key: ValueView,
) -> ObjectView {
    object.filter(
        |entry: (ValueView, ValueView)| !values_equal(entry.0, key),
    )
}

// BTreeSet/BTreeMap operations are specified in vstd only when the key's
// executable comparison is modeled. Value::Ord is iterative and remains
// outside verification, so these wrapper contracts are the narrow boundary.
pub assume_specification[ ValueSet::len ](value: &ValueSet) -> (result: usize)
    ensures
        result == value@.len(),
;

pub assume_specification[ ValueSet::is_empty ](value: &ValueSet) -> (result: bool)
    ensures
        result == (value@.len() == 0),
;

pub assume_specification[ ValueSet::contains ](
    set: &ValueSet,
    value: &Value,
) -> (result: bool)
    ensures
        result == set_contains(set@, value@),
;

pub assume_specification<'a>[ ValueSet::get ](
    set: &'a ValueSet,
    value: &Value,
) -> (result: Option<&'a Value>)
    ensures
        match set_get(set@, value@) {
            Some(found) => {
                &&& result matches Some(stored)
                &&& stored@ == found
            },
            None => result is None,
        },
;

pub assume_specification[ ValueSet::insert ](
    set: &mut ValueSet,
    value: Value,
) -> (result: bool)
    ensures
        result == !set_contains(old(set)@, value@),
        final(set)@ == set_insert(old(set)@, value@),
;

pub assume_specification[ ValueSet::remove ](
    set: &mut ValueSet,
    value: &Value,
) -> (result: bool)
    ensures
        result == set_contains(old(set)@, value@),
        final(set)@ == set_remove(old(set)@, value@),
;

pub assume_specification[ Object::len ](object: &Object) -> (result: usize)
    ensures
        result == object@.len(),
;

pub assume_specification<'a>[ Object::get ](
    object: &'a Object,
    key: &Value,
) -> (result: Option<&'a Value>)
    ensures
        match object_value(object@, key@) {
            Some(value) => {
                &&& result matches Some(stored)
                &&& stored@ == value
            },
            None => result is None,
        },
;

pub assume_specification<'a>[ Object::get_mut ](
    object: &'a mut Object,
    key: &Value,
) -> (result: Option<&'a mut Value>)
    ensures
        match object_value(old(object)@, key@) {
            Some(value) => {
                &&& result matches Some(stored)
                &&& stored@ == value
                &&& final(object)@ == object_insert(
                    old(object)@,
                    key@,
                    final(stored)@,
                )
            },
            None => {
                &&& result is None
                &&& final(object)@ == old(object)@
            },
        },
;

pub assume_specification[ Object::insert ](
    object: &mut Object,
    key: Value,
    value: Value,
) -> (result: Option<Value>)
    ensures
        match object_value(old(object)@, key@) {
            Some(previous) => {
                &&& result matches Some(stored)
                &&& stored@ == previous
            },
            None => result is None,
        },
        final(object)@ == object_insert(
            old(object)@,
            key@,
            value@,
        ),
;

pub assume_specification[ Object::remove ](
    object: &mut Object,
    key: &Value,
) -> (result: Option<Value>)
    ensures
        match object_value(old(object)@, key@) {
            Some(previous) => {
                &&& result matches Some(stored)
                &&& stored@ == previous
            },
            None => result is None,
        },
        final(object)@ == object_remove(old(object)@, key@),
;

pub assume_specification[ <Array as From<Vec<Value>>>::from ](
    values: Vec<Value>,
) -> (result: Array)
    ensures
        result@ == values@.map(
            |i: int, value: Value| value@,
        ),
;

pub assume_specification[ <ValueSet as From<BTreeSet<Value>>>::from ](
    values: BTreeSet<Value>,
) -> (result: ValueSet)
    ensures
        result@ == values@.map(
            |value: Value| value@,
        ),
;

pub assume_specification[ <Object as From<BTreeMap<Value, Value>>>::from ](
    values: BTreeMap<Value, Value>,
) -> (result: Object)
    ensures
        result@ == values@.dom().map(
            |key: Value| (
                key@,
                values@[key]@,
            ),
        ),
;

pub assume_specification[ <Value as From<Array>>::from ](
    value: Array,
) -> (result: Value)
    ensures
        result@ == ValueView::Array(value@),
;

pub assume_specification[ <Value as From<ValueSet>>::from ](
    value: ValueSet,
) -> (result: Value)
    ensures
        result@ == ValueView::Set(value@),
;

pub assume_specification[ <Value as From<Object>>::from ](
    value: Object,
) -> (result: Value)
    ensures
        result@ == ValueView::Object(value@),
;

pub assume_specification[ <Value as From<Vec<Value>>>::from ](
    values: Vec<Value>,
) -> (result: Value)
    ensures
        result@ == ValueView::Array(
            values@.map(
                |i: int, value: Value| value@,
            ),
        ),
;

pub assume_specification[ <Value as From<BTreeSet<Value>>>::from ](
    values: BTreeSet<Value>,
) -> (result: Value)
    ensures
        result@ == ValueView::Set(
            values@.map(
                |value: Value| value@,
            ),
        ),
;

pub assume_specification[ <Value as From<BTreeMap<Value, Value>>>::from ](
    values: BTreeMap<Value, Value>,
) -> (result: Value)
    ensures
        result@ == ValueView::Object(
            values@.dom().map(
                |key: Value| (
                    key@,
                    values@[key]@,
                ),
            ),
        ),
;

#[verifier::accept_recursive_types]
pub enum ValueView {
    Null,
    Bool(bool),
    Number(NumberView),
    String(Seq<char>),
    Array(ArrayView),
    Set(SetView),
    Object(ObjectView),
    Undefined,
}

pub(crate) open spec fn value_view(value: Value) -> ValueView
    decreases value,
{
    match value {
        Value::Null => ValueView::Null,
        Value::Bool(b) => ValueView::Bool(b),
        Value::Number(n) => ValueView::Number(n@),
        Value::String(s) => ValueView::String(s@),
        Value::Array(a) => ValueView::Array(a.deep_view()),
        Value::Set(s) => ValueView::Set(s.deep_view()),
        Value::Object(o) => ValueView::Object(o.deep_view()),
        Value::Undefined => ValueView::Undefined,
    }
}

pub enum IntegerConversion {
    U128,
    I128,
    U64,
    I64,
}

impl IntegerConversion {
    #[verifier::inline]
    pub open spec fn min(self) -> int {
        match self {
            Self::U128 | Self::U64 => 0,
            Self::I128 => i128::MIN as int,
            Self::I64 => i64::MIN as int,
        }
    }

    #[verifier::inline]
    pub open spec fn max(self) -> int {
        match self {
            Self::U128 => u128::MAX as int,
            Self::I128 => i128::MAX as int,
            Self::U64 => u64::MAX as int,
            Self::I64 => i64::MAX as int,
        }
    }

    // Rust float casts saturate. In particular, a round trip can accept a
    // rounded upper endpoint such as 2^64 and return u64::MAX, not 2^64.
    #[verifier::inline]
    pub open spec fn float_integer(self, f: f64) -> Option<int> {
        match self {
            Self::U128 => {
                if f.is_finite_spec()
                    && f.ieee_ge(0.0f64)
                    && spec_f64_fract(f).eq_spec(&0.0f64)
                    && ieee_float_cast::<u128, f64>(ieee_float_cast::<f64, u128>(f)).eq_spec(&f) {
                    Some(ieee_float_cast::<f64, u128>(f) as int)
                } else {
                    None
                }
            },
            Self::I128 => {
                if f.is_finite_spec()
                    && spec_f64_fract(f).eq_spec(&0.0f64)
                    && ieee_float_cast::<i128, f64>(ieee_float_cast::<f64, i128>(f)).eq_spec(&f) {
                    Some(ieee_float_cast::<f64, i128>(f) as int)
                } else {
                    None
                }
            },
            Self::U64 => {
                if f.is_finite_spec()
                    && f.ieee_ge(0.0f64)
                    && spec_f64_fract(f).eq_spec(&0.0f64)
                    && f.ieee_le(ieee_float_cast::<u64, f64>(u64::MAX))
                    && ieee_float_cast::<u64, f64>(ieee_float_cast::<f64, u64>(f)).eq_spec(&f) {
                    Some(ieee_float_cast::<f64, u64>(f) as int)
                } else {
                    None
                }
            },
            Self::I64 => {
                if f.is_finite_spec()
                    && spec_f64_fract(f).eq_spec(&0.0f64)
                    && f.ieee_ge(ieee_float_cast::<i64, f64>(i64::MIN))
                    && f.ieee_le(ieee_float_cast::<i64, f64>(i64::MAX))
                    && ieee_float_cast::<i64, f64>(ieee_float_cast::<f64, i64>(f)).eq_spec(&f) {
                    Some(ieee_float_cast::<f64, i64>(f) as int)
                } else {
                    None
                }
            },
        }
    }
}

#[verifier::inline]
pub open spec fn narrow_integer(value: Option<int>, min: int, max: int) -> Option<int> {
    match value {
        Some(n) => if min <= n <= max { Some(n) } else { None },
        None => None,
    }
}

impl ValueView {
    #[verifier::inline]
    pub open spec fn integer(self, conversion: IntegerConversion) -> Option<int> {
        match self {
            Self::Number(NumberView::Integer(n)) =>
                narrow_integer(Some(n), conversion.min(), conversion.max()),
            Self::Number(NumberView::Float(f)) => conversion.float_integer(f),
            _ => None,
        }
    }

    pub open spec fn rank(self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Bool(_) => 1,
            Self::Number(_) => 2,
            Self::String(_) => 3,
            Self::Array(_) => 4,
            Self::Set(_) => 5,
            Self::Object(_) => 6,
            Self::Undefined => 7,
        }
    }
}

} // verus!

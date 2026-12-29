// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

#![allow(
    clippy::indexing_slicing,
    clippy::shadow_unrelated,
    clippy::option_if_let_else,
    clippy::semicolon_if_nothing_returned,
    clippy::pattern_type_mismatch,
    clippy::unused_trait_names,
    clippy::as_conversions
)] // value helpers index paths directly for performance

mod array;
#[cfg(verus_keep_ghost)]
mod clone_assumptions;
mod dom;
mod object;
mod set;

#[cfg(feature = "std")]
mod interning;

#[cfg(test)]
pub(crate) mod tests;

#[allow(unused_imports)] // surface for downstream PRs
pub use array::{Array, ArrayCursor, ArrayIntoIter, ArrayIter, ArrayIterMut};
pub use object::{IntoIter, Iter, IterMut, Object};
pub(crate) use set::Iter as SetIter;
#[allow(unused_imports)] // surface for downstream PRs
pub use set::Set;

#[cfg(feature = "rvm")]
#[allow(unused_imports)] // surface for downstream PRs
pub use object::ObjectCursor;
#[allow(unused_imports)] // surface for downstream PRs
pub use set::SetCursor;

use crate::number::Number;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
use core::cell::Cell;
use core::fmt;
#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
use core::marker::PhantomData;
use core::ops;

use core::convert::AsRef;
use core::str::FromStr;

use anyhow::{anyhow, bail, Result};
use serde::de::{self, Deserializer, Error as DeError, MapAccess, SeqAccess, Visitor};
use serde::ser::Serializer;
use serde::{Deserialize, Serialize};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::verify::number_specs::*;
#[cfg(verus_keep_ghost)]
use crate::verify::value_cmp::*;
#[cfg(verus_keep_ghost)]
use crate::verify::value_specs::*;
#[cfg(verus_keep_ghost)]
use vstd::float::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
    broadcast use crate::verify::rc_assumptions::axiom_make_mut_clone;
}

use crate::*;

/// A value in a Rego document.
///
/// Value is similar to a [`serde_json::value::Value`], but has the following additional
/// capabilities:
///    - [`Value::Set`] variant to represent sets.
///    - [`Value::Undefined`] variant to represent absence of value.
//     - [`Value::Object`] keys can be other values, not just strings.
///    - [`Value::Number`] has at least 100 digits of precision for computations.
///
/// Value can be efficiently cloned due to the use of reference counting.
/// Container release, comparisons, Debug formatting, and JSON output through
/// [`Display`](fmt::Display) and [`Value::to_json_str`] use iterative traversal.
/// Generic serde serialization accepts up to 64 simultaneously active Regorus array,
/// set, or object serializers (inclusive), counting a directly serialized container
/// as well. Scalars consume no budget. Non-string object keys use iterative JSON
/// encoding and consume no callback budget. This is not a Value nesting/admission
/// limit and does not restrict the iterative output methods above. Stack use by
/// the surrounding caller and serializer remains implementation-dependent.
///
/// Generic serde deserialization and the JSON/YAML text readers accept up to
/// 32 nested containers, including structured keys. `Value::from(dom)` for an
/// owned JSON/YAML DOM uses iterative traversal instead of this reader limit.
#[verus_verify]
#[verus_verify(accept_recursive_types)]
#[verus_verify(external_derive)]
#[derive(Clone)]
pub enum Value {
    /// JSON null.
    Null,

    /// JSON boolean.
    Bool(bool),

    /// JSON number.
    /// At least 100 digits of precision.
    Number(Number),

    /// JSON string.
    String(Rc<str>),

    /// JSON array.
    Array(Rc<Array>),

    /// A set of values.
    /// No JSON equivalent.
    /// Sets are serialized as arrays in JSON.
    Set(Rc<Set>),

    /// An object.
    /// Unlike JSON, keys can be any value, not just string.
    Object(Rc<Object>),

    /// Undefined value.
    /// Used to indicate the absence of a value.
    Undefined,
}

// Drain final owners explicitly. `into_inner` also handles concurrent Arc
// releases: exactly one caller receives the payload, unlike try_unwrap().ok().
// Iterator continuations bound scratch space by depth rather than container width;
// exhausted iterators are released before descending into their final child.
enum ReleaseFrame {
    Value(Value),
    Array(ArrayIntoIter),
    Set(set::IntoIter),
    Object(IntoIter),
}

fn release_values(first: ReleaseFrame) {
    let mut pending = Vec::new();
    let mut current = Some(first);
    while let Some(frame) = current.take().or_else(|| pending.pop()) {
        match frame {
            ReleaseFrame::Value(value) => match value {
                Value::Array(a) => {
                    if let Some(a) = Rc::into_inner(a) {
                        current = Some(ReleaseFrame::Array(a.into_iter()));
                    }
                }
                Value::Set(s) => {
                    if let Some(s) = Rc::into_inner(s) {
                        current = Some(ReleaseFrame::Set(s.into_iter()));
                    }
                }
                Value::Object(o) => {
                    if let Some(o) = Rc::into_inner(o) {
                        current = Some(ReleaseFrame::Object(o.into_iter()));
                    }
                }
                _ => {}
            },
            ReleaseFrame::Array(mut iter) => {
                if let Some(value) = iter.next() {
                    current = Some(ReleaseFrame::Value(value));
                    if iter.len() != 0 {
                        pending.push(ReleaseFrame::Array(iter));
                    }
                }
            }
            ReleaseFrame::Set(mut iter) => {
                if let Some(value) = iter.next() {
                    current = Some(ReleaseFrame::Value(value));
                    if iter.len() != 0 {
                        pending.push(ReleaseFrame::Set(iter));
                    }
                }
            }
            ReleaseFrame::Object(mut iter) => {
                if let Some((key, value)) = iter.next() {
                    if iter.len() != 0 {
                        pending.push(ReleaseFrame::Object(iter));
                    }
                    pending.push(ReleaseFrame::Value(value));
                    current = Some(ReleaseFrame::Value(key));
                }
            }
        }
    }
}

#[verus_verify]
enum CompareFrame<'a> {
    Value(&'a Value, &'a Value),
    Array(ArrayIter<'a>, ArrayIter<'a>),
    Set(set::Iter<'a>, set::Iter<'a>),
    Object(Iter<'a>, Iter<'a>),
}

#[cfg(verus_keep_ghost)]
include!("../verify/value_compare.rs");

#[verus_verify]
#[verus_spec(result =>
    ensures
        comparison_result(frame_order(frame_model(first)), result, equality),
)]
fn compare_values(first: CompareFrame<'_>, equality: Option<bool>) -> core::cmp::Ordering {
    compare_frames_infallible(first, equality)
}

#[cfg(feature = "rvm")]
#[verus_verify]
#[verus_spec(result =>
    ensures
        comparison_result(
            value_cmp(left@, right@),
            result,
            if equality { Some(true) } else { None },
        ),
)]
pub(crate) fn compare_unchecked(
    left: &Value,
    right: &Value,
    equality: bool,
) -> core::cmp::Ordering {
    proof! {
        lemma_frame_model(CompareFrame::Value(left, right));
        reveal(frame_order);
    }
    compare_values(CompareFrame::Value(left, right), equality.then_some(true))
}

#[cfg(feature = "rvm")]
#[verus_verify]
#[verus_spec(result =>
    requires
        checkpoint_callable(*old(checkpoint)),
    ensures
        result matches Ok(order) ==>
            comparison_result(value_cmp(left@, right@), order, Some(equality)),
        checkpoint_infallible(*old(checkpoint)) ==> result is Ok,
)]
pub(crate) fn compare_checked<E>(
    left: &Value,
    right: &Value,
    equality: bool,
    checkpoint: &mut impl FnMut() -> core::result::Result<(), E>,
) -> core::result::Result<core::cmp::Ordering, E> {
    proof! {
        lemma_frame_model(CompareFrame::Value(left, right));
        reveal(frame_order);
    }
    compare_frames(CompareFrame::Value(left, right), Some(equality), checkpoint)
}

// `compare_frames_infallible` duplicates this function without the checkpoint; keep the two in
// sync. See the comment there for why the duplication is needed.
#[cfg(feature = "rvm")]
#[verus_verify]
#[verus_spec(result =>
    requires
        checkpoint_callable(*old(checkpoint)),
    ensures
        result matches Ok(order) ==>
            comparison_result(frame_order(frame_model(first)), order, equality),
        checkpoint_infallible(*old(checkpoint)) ==> result is Ok,
)]
fn compare_frames<E>(
    first: CompareFrame<'_>,
    equality: Option<bool>,
    checkpoint: &mut impl FnMut() -> core::result::Result<(), E>,
) -> core::result::Result<core::cmp::Ordering, E> {
    use core::cmp::Ordering;
    proof_decl! {
        let ghost expected = frame_order(frame_model(first));
        let ghost mut modeled = seq![frame_model(first)];
        let ghost mut raw_pending = Seq::<CompareFrame<'_>>::empty();
    }
    proof! {
        lemma_pending_model(Seq::empty());
        lemma_stack_empty(Seq::empty());
        lemma_stack_push(Seq::empty(), frame_model(first));
    }
    let mut pending = Vec::new();
    let mut current = Some(first);
    // A `match` rather than `current.take().or_else(|| pending.pop())`: vstd has no
    // specification for `Option::or_else`, and Verus does not support closures that mutably
    // capture `pending`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            checkpoint_callable(*checkpoint),
            modeled == comparison_stack(pending@, current),
            pending@ == raw_pending,
            pending_model(pending@).len() == pending@.len(),
            stack_order(modeled) == expected,
            modeled.len() == 0 ==> expected == Ordering::Equal,
            expected == frame_order(frame_model(first)),
        ensures expected == Ordering::Equal,
        decreases stack_size(modeled),
    ))]
    while let Some(frame) = match current.take() {
        None => pending.pop(),
        frame => frame,
    } {
        proof_decl! {
            let ghost before = modeled;
            let ghost raw_rest = pending@;
            let ghost rest = pending_model(pending@);
            let ghost popped = frame;
            let ghost this = frame_model(frame);
        }
        proof! {
            assert(modeled == rest.push(this)) by {
                if raw_pending.len() > 0 {
                    lemma_pending_pop(raw_pending);
                }
            }
            lemma_pending_model(raw_rest);
            lemma_popped_steps(raw_rest, popped, equality);
        }
        checkpoint()?;
        let order = match frame {
            CompareFrame::Value(a, b) => match (a, b) {
                (Value::Null, Value::Null) | (Value::Undefined, Value::Undefined) => {
                    Ordering::Equal
                }
                (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
                (Value::Number(a), Value::Number(b)) => a.cmp(b),
                (Value::String(a), Value::String(b)) => {
                    if equality.is_none() {
                        proof! {
                            lemma_string_step(raw_rest, popped, equality);
                        }
                        a.cmp(b)
                    } else if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ok(Ordering::Less);
                    } else {
                        proof_decl! {
                            let ghost sa = a.spec_bytes();
                            let ghost sb = b.spec_bytes();
                        }
                        proof! {
                            lemma_string_frame(popped);
                        }
                        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                            invariant
                                checkpoint_callable(*checkpoint),
                                sa.len() <= usize::MAX,
                                sb.len() <= usize::MAX,
                                iter.seq().len() == byte_chunk_pairs(sa, sb),
                                forall|i: int| #![trigger iter.seq()[i]]
                                    0 <= i < iter.seq().len() ==>
                                        iter.seq()[i].0@ == byte_chunk(sa, i)
                                            && iter.seq()[i].1@ == byte_chunk(sb, i),
                                sa.take(byte_prefix_len(sa, iter.index()))
                                    == sb.take(byte_prefix_len(sb, iter.index())),
                                string_frame_order(this, sa, sb),
                                modeled == rest.push(this),
                                stack_order(modeled) == expected,
                                expected == frame_order(frame_model(first)),
                        ))]
                        for (a, b) in a.as_bytes().chunks(256).zip(b.as_bytes().chunks(256)) {
                            proof! {
                                crate::verify::slice_assumptions::axiom_slice_u8_cmp();
                                let i = iter.index();
                                assert(a@ == byte_chunk(sa, i) && b@ == byte_chunk(sb, i));
                            }
                            checkpoint()?;
                            let order = a.cmp(b);
                            if !order.is_eq() {
                                proof! {
                                    let i = iter.index();
                                    let prefix = 256 * i;
                                    assert(byte_prefix_len(sa, i) == prefix);
                                    assert(byte_prefix_len(sb, i) == prefix);
                                    lemma_bytes_cmp_skip(sa, sb, prefix);
                                    assert(byte_chunk(sa, i)
                                        =~= sa.skip(prefix).take(min_len(sa.skip(prefix), 256)));
                                    assert(byte_chunk(sb, i)
                                        =~= sb.skip(prefix).take(min_len(sb.skip(prefix), 256)));
                                    lemma_bytes_cmp_take(sa.skip(prefix), sb.skip(prefix), 256);
                                    reveal(string_frame_order);
                                    lemma_stack_atomic(rest, this, order, equality);
                                }
                                return Ok(order);
                            }
                            proof! {
                                let i = iter.index();
                                lemma_bytes_cmp_equal(byte_chunk(sa, i), byte_chunk(sb, i));
                                assert(sa.take(byte_prefix_len(sa, i + 1))
                                    =~= sa.take(byte_prefix_len(sa, i)) + byte_chunk(sa, i));
                                assert(sb.take(byte_prefix_len(sb, i + 1))
                                    =~= sb.take(byte_prefix_len(sb, i)) + byte_chunk(sb, i));
                            }
                        }
                        proof! {
                            lemma_string_tail_step(raw_rest, popped, equality);
                        }
                        a.len().cmp(&b.len())
                    }
                }
                (Value::Array(a), Value::Array(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ok(Ordering::Less);
                    } else {
                        pending.push(CompareFrame::Array(a.iter(), b.iter()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                (Value::Set(a), Value::Set(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ok(Ordering::Less);
                    } else {
                        pending.push(CompareFrame::Set(a.iter_sorted(), b.iter_sorted()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                (Value::Object(a), Value::Object(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ok(Ordering::Less);
                    } else {
                        pending.push(CompareFrame::Object(a.iter_sorted(), b.iter_sorted()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                _ => value_rank(a).cmp(&value_rank(b)),
            },
            CompareFrame::Array(mut a, mut b) => match (a.next(), b.next()) {
                (Some(a_value), Some(b_value)) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Array(a, b);
                    }
                    pending.push(CompareFrame::Array(a, b));
                    pending.push(CompareFrame::Value(a_value, b_value));
                    proof! {
                        lemma_advance_values(
                            raw_rest, popped, tail, a_value, b_value, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
            CompareFrame::Set(mut a, mut b) => match (a.next(), b.next()) {
                (Some(a_value), Some(b_value)) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Set(a, b);
                    }
                    pending.push(CompareFrame::Set(a, b));
                    pending.push(CompareFrame::Value(a_value, b_value));
                    proof! {
                        lemma_advance_values(
                            raw_rest, popped, tail, a_value, b_value, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
            CompareFrame::Object(mut a, mut b) => match (a.next(), b.next()) {
                (Some((ak, av)), Some((bk, bv))) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Object(a, b);
                    }
                    pending.push(CompareFrame::Object(a, b));
                    pending.push(CompareFrame::Value(av, bv));
                    pending.push(CompareFrame::Value(ak, bk));
                    proof! {
                        lemma_advance_entries(
                            raw_rest, popped, tail, ak, av, bk, bv, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
        };
        proof! {
            lemma_step(rest.push(this), pending@, order, equality);
            lemma_pending_model(pending@);
        }
        if order != Ordering::Equal {
            return Ok(order);
        }
        proof! {
            raw_pending = pending@;
            modeled = pending_model(pending@);
            if modeled.len() == 0 {
                lemma_stack_empty(modeled);
            }
        }
    }
    Ok(Ordering::Equal)
}

// A copy of `compare_frames` without the checkpoint; keep the two in sync.
//
// The copy lets `compare_values` (behind `Value`'s `PartialEq` and `Ord`, and `compare_unchecked`)
// be verified rather than trusted via `external_body`. Its pre-verification form, which shared
// `compare_frames`, does not verify with Verus 545a5ae:
//
//     match compare_frames(first, equality, &mut || Ok::<(), Infallible>(())) {
//         Ok(order) => order,
//         Err(never) => match never {},
//     }
//
// - `compare_frames` requires `checkpoint_callable` and guarantees `Ok` only under
//   `checkpoint_infallible`. Both quantify over every value of the callback type, but Verus
//   proves `call_requires`/`call_ensures` only for the specific callback value. A named fn
//   fails the same way: Verus does not encode that a fn-item type has only one value.
// - Verus does not support the zero-arm `match never {}`.
//
// After upgrading Verus, retry sharing `compare_frames` and delete this copy if that verifies.
#[verus_verify]
#[verus_spec(result =>
    ensures
        comparison_result(frame_order(frame_model(first)), result, equality),
)]
fn compare_frames_infallible(
    first: CompareFrame<'_>,
    equality: Option<bool>,
) -> core::cmp::Ordering {
    use core::cmp::Ordering;
    proof_decl! {
        let ghost expected = frame_order(frame_model(first));
        let ghost mut modeled = seq![frame_model(first)];
        let ghost mut raw_pending = Seq::<CompareFrame<'_>>::empty();
    }
    proof! {
        lemma_pending_model(Seq::empty());
        lemma_stack_empty(Seq::empty());
        lemma_stack_push(Seq::empty(), frame_model(first));
    }
    let mut pending = Vec::new();
    let mut current = Some(first);
    // A `match` rather than `current.take().or_else(|| pending.pop())`: vstd has no
    // specification for `Option::or_else`, and Verus does not support closures that mutably
    // capture `pending`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            modeled == comparison_stack(pending@, current),
            pending@ == raw_pending,
            pending_model(pending@).len() == pending@.len(),
            stack_order(modeled) == expected,
            modeled.len() == 0 ==> expected == Ordering::Equal,
            expected == frame_order(frame_model(first)),
        ensures expected == Ordering::Equal,
        decreases stack_size(modeled),
    ))]
    while let Some(frame) = match current.take() {
        None => pending.pop(),
        frame => frame,
    } {
        proof_decl! {
            let ghost before = modeled;
            let ghost raw_rest = pending@;
            let ghost rest = pending_model(pending@);
            let ghost popped = frame;
            let ghost this = frame_model(frame);
        }
        proof! {
            assert(modeled == rest.push(this)) by {
                if raw_pending.len() > 0 {
                    lemma_pending_pop(raw_pending);
                }
            }
            lemma_pending_model(raw_rest);
            lemma_popped_steps(raw_rest, popped, equality);
        }
        let order = match frame {
            CompareFrame::Value(a, b) => match (a, b) {
                (Value::Null, Value::Null) | (Value::Undefined, Value::Undefined) => {
                    Ordering::Equal
                }
                (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
                (Value::Number(a), Value::Number(b)) => a.cmp(b),
                (Value::String(a), Value::String(b)) => {
                    if equality.is_none() {
                        proof! {
                            lemma_string_step(raw_rest, popped, equality);
                        }
                        a.cmp(b)
                    } else if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ordering::Less;
                    } else {
                        proof_decl! {
                            let ghost sa = a.spec_bytes();
                            let ghost sb = b.spec_bytes();
                        }
                        proof! {
                            lemma_string_frame(popped);
                        }
                        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                            invariant
                                sa.len() <= usize::MAX,
                                sb.len() <= usize::MAX,
                                iter.seq().len() == byte_chunk_pairs(sa, sb),
                                forall|i: int| #![trigger iter.seq()[i]]
                                    0 <= i < iter.seq().len() ==>
                                        iter.seq()[i].0@ == byte_chunk(sa, i)
                                            && iter.seq()[i].1@ == byte_chunk(sb, i),
                                sa.take(byte_prefix_len(sa, iter.index()))
                                    == sb.take(byte_prefix_len(sb, iter.index())),
                                string_frame_order(this, sa, sb),
                                modeled == rest.push(this),
                                stack_order(modeled) == expected,
                                expected == frame_order(frame_model(first)),
                        ))]
                        for (a, b) in a.as_bytes().chunks(256).zip(b.as_bytes().chunks(256)) {
                            proof! {
                                crate::verify::slice_assumptions::axiom_slice_u8_cmp();
                                let i = iter.index();
                                assert(a@ == byte_chunk(sa, i) && b@ == byte_chunk(sb, i));
                            }
                            let order = a.cmp(b);
                            if !order.is_eq() {
                                proof! {
                                    let i = iter.index();
                                    let prefix = 256 * i;
                                    assert(byte_prefix_len(sa, i) == prefix);
                                    assert(byte_prefix_len(sb, i) == prefix);
                                    lemma_bytes_cmp_skip(sa, sb, prefix);
                                    assert(byte_chunk(sa, i)
                                        =~= sa.skip(prefix).take(min_len(sa.skip(prefix), 256)));
                                    assert(byte_chunk(sb, i)
                                        =~= sb.skip(prefix).take(min_len(sb.skip(prefix), 256)));
                                    lemma_bytes_cmp_take(sa.skip(prefix), sb.skip(prefix), 256);
                                    reveal(string_frame_order);
                                    lemma_stack_atomic(rest, this, order, equality);
                                }
                                return order;
                            }
                            proof! {
                                let i = iter.index();
                                lemma_bytes_cmp_equal(byte_chunk(sa, i), byte_chunk(sb, i));
                                assert(sa.take(byte_prefix_len(sa, i + 1))
                                    =~= sa.take(byte_prefix_len(sa, i)) + byte_chunk(sa, i));
                                assert(sb.take(byte_prefix_len(sb, i + 1))
                                    =~= sb.take(byte_prefix_len(sb, i)) + byte_chunk(sb, i));
                            }
                        }
                        proof! {
                            lemma_string_tail_step(raw_rest, popped, equality);
                        }
                        a.len().cmp(&b.len())
                    }
                }
                (Value::Array(a), Value::Array(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ordering::Less;
                    } else {
                        pending.push(CompareFrame::Array(a.iter(), b.iter()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                (Value::Set(a), Value::Set(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ordering::Less;
                    } else {
                        pending.push(CompareFrame::Set(a.iter_sorted(), b.iter_sorted()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                (Value::Object(a), Value::Object(b)) => {
                    if Rc::ptr_eq(a, b) {
                        proof! {
                            lemma_same_step(raw_rest, popped, equality);
                        }
                        Ordering::Equal
                    } else if equality == Some(true) && a.len() != b.len() {
                        proof! {
                            lemma_differ_step(raw_rest, popped, equality);
                        }
                        return Ordering::Less;
                    } else {
                        pending.push(CompareFrame::Object(a.iter_sorted(), b.iter_sorted()));
                        proof! {
                            lemma_expand_step(raw_rest, popped, pending@, equality);
                        }
                        Ordering::Equal
                    }
                }
                _ => value_rank(a).cmp(&value_rank(b)),
            },
            CompareFrame::Array(mut a, mut b) => match (a.next(), b.next()) {
                (Some(a_value), Some(b_value)) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Array(a, b);
                    }
                    pending.push(CompareFrame::Array(a, b));
                    pending.push(CompareFrame::Value(a_value, b_value));
                    proof! {
                        lemma_advance_values(
                            raw_rest, popped, tail, a_value, b_value, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
            CompareFrame::Set(mut a, mut b) => match (a.next(), b.next()) {
                (Some(a_value), Some(b_value)) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Set(a, b);
                    }
                    pending.push(CompareFrame::Set(a, b));
                    pending.push(CompareFrame::Value(a_value, b_value));
                    proof! {
                        lemma_advance_values(
                            raw_rest, popped, tail, a_value, b_value, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
            CompareFrame::Object(mut a, mut b) => match (a.next(), b.next()) {
                (Some((ak, av)), Some((bk, bv))) => {
                    proof_decl! {
                        let ghost tail = CompareFrame::Object(a, b);
                    }
                    pending.push(CompareFrame::Object(a, b));
                    pending.push(CompareFrame::Value(av, bv));
                    pending.push(CompareFrame::Value(ak, bk));
                    proof! {
                        lemma_advance_entries(
                            raw_rest, popped, tail, ak, av, bk, bv, pending@, equality,
                        );
                    }
                    Ordering::Equal
                }
                (a, b) => a.is_some().cmp(&b.is_some()),
            },
        };
        proof! {
            lemma_step(rest.push(this), pending@, order, equality);
            lemma_pending_model(pending@);
        }
        if order != Ordering::Equal {
            return order;
        }
        proof! {
            raw_pending = pending@;
            modeled = pending_model(pending@);
            if modeled.len() == 0 {
                lemma_stack_empty(modeled);
            }
        }
    }
    Ordering::Equal
}

/// An owned policy value with bounded diagnostic Display and Debug formatting.
///
/// The original value is retained for explicit inspection. This type does not
/// guarantee PII redaction.
#[derive(Clone, PartialEq, Eq)]
pub struct DiagnosticValue(Value);

impl DiagnosticValue {
    /// Borrow the original, unsummarized value.
    pub const fn as_value(&self) -> &Value {
        &self.0
    }

    /// Recover the original, unsummarized value.
    pub fn into_value(self) -> Value {
        self.0
    }
}

impl From<Value> for DiagnosticValue {
    fn from(value: Value) -> Self {
        Self(value)
    }
}

impl fmt::Display for DiagnosticValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.diagnostic().fmt(f)
    }
}

impl fmt::Debug for DiagnosticValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

pub(crate) struct ValueSummary<'a>(&'a Value);
pub(crate) struct ValueDiagnostic<'a>(&'a Value);

impl Value {
    pub(crate) const fn summary(&self) -> ValueSummary<'_> {
        ValueSummary(self)
    }

    pub(crate) const fn diagnostic(&self) -> ValueDiagnostic<'_> {
        ValueDiagnostic(self)
    }
}

impl fmt::Display for ValueDiagnostic<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Value::Null | Value::Bool(_) | Value::Undefined => self.0.fmt(f),
            Value::Number(Number::Int(_) | Number::UInt(_) | Number::Float(_)) => self.0.fmt(f),
            Value::String(s) if s.len() <= 64 => self.0.fmt(f),
            _ => self.0.summary().fmt(f),
        }
    }
}

impl fmt::Display for ValueSummary<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Value::Null => f.write_str("Null"),
            Value::Bool(_) => f.write_str("Bool"),
            Value::Number(_) => f.write_str("Number"),
            Value::String(s) => write!(f, "String(bytes={})", s.len()),
            Value::Array(a) => write!(f, "Array(len={})", a.len()),
            Value::Set(s) => write!(f, "Set(len={})", s.len()),
            Value::Object(o) => write!(f, "Object(len={})", o.len()),
            Value::Undefined => f.write_str("Undefined"),
        }
    }
}

#[verus_spec(result =>
    ensures
        result == value@.rank(),
)]
const fn value_rank(value: &Value) -> u8 {
    match value {
        Value::Null => 0,
        Value::Bool(_) => 1,
        Value::Number(_) => 2,
        Value::String(_) => 3,
        Value::Array(_) => 4,
        Value::Set(_) => 5,
        Value::Object(_) => 6,
        Value::Undefined => 7,
    }
}

#[verus_verify]
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        proof! {
            lemma_frame_model(CompareFrame::Value(self, other));
            reveal(frame_order);
        }
        compare_values(CompareFrame::Value(self, other), Some(true)).is_eq()
    }
}

#[verus_verify]
impl Eq for Value {}

#[verus_verify]
impl Ord for Value {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        proof! {
            lemma_frame_model(CompareFrame::Value(self, other));
            reveal(frame_order);
        }
        compare_values(CompareFrame::Value(self, other), None)
    }
}

#[verus_verify]
impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

enum JsonFrame<'a> {
    Value(&'a Value, Option<usize>),
    Array(ArrayIter<'a>, Option<usize>, bool),
    Set(set::Iter<'a>, Option<usize>, bool),
    Object(Iter<'a>, Option<usize>, bool),
    Key(&'a Value),
    EndKey(Vec<u8>),
    Text(&'static str),
    QueryResults(&'a QueryResults),
    Results(core::slice::Iter<'a, QueryResult>, bool),
    Result(&'a QueryResult),
    Expressions(core::slice::Iter<'a, Expression>, bool),
    Expression(&'a Expression),
    ExpressionMetadata(&'a Expression),
}

struct JsonOutput<'a, E> {
    bytes: Vec<u8>,
    checkpoint: &'a mut dyn FnMut() -> core::result::Result<(), E>,
    #[cfg(feature = "std")]
    error: Option<E>,
}

impl<E: From<anyhow::Error>> JsonOutput<'_, E> {
    fn append(&mut self, bytes: &[u8]) -> core::result::Result<(), E> {
        for chunk in bytes.chunks(4096) {
            (self.checkpoint)()?;
            let needed = self
                .bytes
                .len()
                .checked_add(chunk.len())
                .ok_or_else(|| anyhow::anyhow!("JSON output capacity overflow"))?;
            if needed > self.bytes.capacity() {
                let growing = needed.max(self.bytes.capacity().saturating_mul(2));
                #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
                let growing = {
                    use crate::utils::limits::check_memory_allocation;
                    if check_memory_allocation(growing).is_ok() {
                        growing
                    } else {
                        check_memory_allocation(needed).map_err(anyhow::Error::new)?;
                        needed
                    }
                };
                self.bytes
                    .try_reserve_exact(growing.saturating_sub(self.bytes.len()))
                    .map_err(anyhow::Error::new)?;
                (self.checkpoint)()?;
            }
            self.bytes.extend_from_slice(chunk);
            (self.checkpoint)()?;
        }
        Ok(())
    }

    fn indent(&mut self, depth: Option<usize>) -> core::result::Result<(), E> {
        if let Some(depth) = depth {
            self.append(b"\n")?;
            let mut remaining = depth
                .checked_mul(2)
                .ok_or_else(|| anyhow::anyhow!("JSON indentation size overflow"))?;
            const SPACES: [u8; 128] = [b' '; 128];
            while remaining != 0 {
                let count = remaining.min(SPACES.len());
                self.append(&SPACES[..count])?;
                remaining = remaining.saturating_sub(count);
            }
        }
        Ok(())
    }

    fn scalar<T: Serialize + ?Sized>(&mut self, value: &T) -> core::result::Result<(), E> {
        #[cfg(feature = "std")]
        {
            let result = value.serialize(&mut serde_json::Serializer::new(&mut *self));
            if let Some(error) = self.error.take() {
                return Err(error);
            }
            result.map_err(anyhow::Error::new)?;
            Ok(())
        }
        // serde_json does not expose its writer-based Serializer without std.
        #[cfg(not(feature = "std"))]
        {
            self.append(&serde_json::to_vec(value).map_err(anyhow::Error::new)?)
        }
    }
}

#[cfg(feature = "std")]
impl<E: From<anyhow::Error>> std::io::Write for JsonOutput<'_, E> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.append(bytes).map_err(|error| {
            self.error = Some(error);
            std::io::Error::other("JSON output resource failure")
        })?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Value {
    // Keep JSON-specific traversal independent of serde's recursive callbacks.
    // Key frames capture JSON before quoting non-string object keys, including
    // objects whose keys themselves contain non-string keys.
    pub(crate) fn json_string(&self, pretty: bool) -> Result<String> {
        self.json_string_with_checkpoint(pretty, &mut || {
            crate::utils::limits::enforce_memory_limit().map_err(anyhow::Error::new)
        })
    }

    fn json_string_with_checkpoint<E: From<anyhow::Error>>(
        &self,
        pretty: bool,
        checkpoint: &mut dyn FnMut() -> core::result::Result<(), E>,
    ) -> core::result::Result<String, E> {
        Self::json_frames_with_checkpoint(JsonFrame::Value(self, pretty.then_some(0)), checkpoint)
    }

    fn json_frames_with_checkpoint<E: From<anyhow::Error>>(
        first: JsonFrame<'_>,
        checkpoint: &mut dyn FnMut() -> core::result::Result<(), E>,
    ) -> core::result::Result<String, E> {
        let mut output = JsonOutput {
            bytes: Vec::new(),
            checkpoint,
            #[cfg(feature = "std")]
            error: None,
        };
        let mut pending = vec![first];
        while let Some(frame) = pending.pop() {
            (output.checkpoint)()?;
            match frame {
                JsonFrame::Value(value, depth) => match value {
                    Value::Array(a) => {
                        output.append(b"[")?;
                        pending.push(JsonFrame::Array(a.iter(), depth, true));
                    }
                    Value::Set(s) => {
                        output.append(b"[")?;
                        pending.push(JsonFrame::Set(s.iter_sorted(), depth, true));
                    }
                    Value::Object(o) => {
                        output.append(b"{")?;
                        pending.push(JsonFrame::Object(o.iter_sorted(), depth, true));
                    }
                    _ => output.scalar(value)?,
                },
                JsonFrame::Array(mut iter, depth, first) => {
                    if let Some(value) = iter.next() {
                        if !first {
                            output.append(b",")?;
                        }
                        let child_depth = depth.map(|d| d.saturating_add(1));
                        output.indent(child_depth)?;
                        pending.push(JsonFrame::Array(iter, depth, false));
                        pending.push(JsonFrame::Value(value, child_depth));
                    } else {
                        if !first {
                            output.indent(depth)?;
                        }
                        output.append(b"]")?;
                    }
                }
                JsonFrame::Set(mut iter, depth, first) => {
                    if let Some(value) = iter.next() {
                        if !first {
                            output.append(b",")?;
                        }
                        let child_depth = depth.map(|d| d.saturating_add(1));
                        output.indent(child_depth)?;
                        pending.push(JsonFrame::Set(iter, depth, false));
                        pending.push(JsonFrame::Value(value, child_depth));
                    } else {
                        if !first {
                            output.indent(depth)?;
                        }
                        output.append(b"]")?;
                    }
                }
                JsonFrame::Object(mut iter, depth, first) => {
                    if let Some((key, value)) = iter.next() {
                        if !first {
                            output.append(b",")?;
                        }
                        let child_depth = depth.map(|d| d.saturating_add(1));
                        output.indent(child_depth)?;
                        pending.push(JsonFrame::Object(iter, depth, false));
                        pending.push(JsonFrame::Value(value, child_depth));
                        pending.push(JsonFrame::Text(if depth.is_some() { ": " } else { ":" }));
                        pending.push(JsonFrame::Key(key));
                    } else {
                        if !first {
                            output.indent(depth)?;
                        }
                        output.append(b"}")?;
                    }
                }
                JsonFrame::Key(Value::String(key)) => {
                    output.scalar(key)?;
                }
                JsonFrame::Key(key) => {
                    pending.push(JsonFrame::EndKey(core::mem::take(&mut output.bytes)));
                    pending.push(JsonFrame::Value(key, None));
                }
                JsonFrame::EndKey(parent) => {
                    let key = String::from_utf8(core::mem::take(&mut output.bytes))
                        .map_err(anyhow::Error::new)?;
                    output.bytes = parent;
                    output.scalar(&key)?;
                }
                JsonFrame::Text(text) => output.append(text.as_bytes())?,
                // Query wrappers keep Serde's field order and omit-empty rules;
                // their Value fields share the iterative encoder and resource checks.
                JsonFrame::QueryResults(results) => {
                    output.append(b"{")?;
                    if results.result.is_empty() {
                        output.append(b"}")?;
                    } else {
                        output.indent(Some(1))?;
                        output.append(b"\"result\": [")?;
                        pending.push(JsonFrame::Text("\n}"));
                        pending.push(JsonFrame::Results(results.result.iter(), true));
                    }
                }
                JsonFrame::Results(mut iter, first) => {
                    if let Some(result) = iter.next() {
                        if !first {
                            output.append(b",")?;
                        }
                        output.indent(Some(2))?;
                        pending.push(JsonFrame::Results(iter, false));
                        pending.push(JsonFrame::Result(result));
                    } else {
                        if !first {
                            output.indent(Some(1))?;
                        }
                        output.append(b"]")?;
                    }
                }
                JsonFrame::Result(result) => {
                    output.append(b"{")?;
                    output.indent(Some(3))?;
                    output.append(b"\"expressions\": [")?;
                    pending.push(JsonFrame::Text("\n    }"));
                    if !result.bindings.is_empty_object() {
                        pending.push(JsonFrame::Value(&result.bindings, Some(3)));
                        pending.push(JsonFrame::Text(",\n      \"bindings\": "));
                    }
                    pending.push(JsonFrame::Expressions(result.expressions.iter(), true));
                }
                JsonFrame::Expressions(mut iter, first) => {
                    if let Some(expression) = iter.next() {
                        if !first {
                            output.append(b",")?;
                        }
                        output.indent(Some(4))?;
                        pending.push(JsonFrame::Expressions(iter, false));
                        pending.push(JsonFrame::Expression(expression));
                    } else {
                        if !first {
                            output.indent(Some(3))?;
                        }
                        output.append(b"]")?;
                    }
                }
                JsonFrame::Expression(expression) => {
                    output.append(b"{")?;
                    output.indent(Some(5))?;
                    output.append(b"\"value\": ")?;
                    pending.push(JsonFrame::ExpressionMetadata(expression));
                    pending.push(JsonFrame::Value(&expression.value, Some(5)));
                }
                JsonFrame::ExpressionMetadata(expression) => {
                    output.append(b",")?;
                    output.indent(Some(5))?;
                    output.append(b"\"text\": ")?;
                    output.scalar(expression.text.as_ref())?;
                    output.append(b",")?;
                    output.indent(Some(5))?;
                    output.append(b"\"location\": {")?;
                    output.indent(Some(6))?;
                    output.append(b"\"row\": ")?;
                    output.scalar(&expression.location.row)?;
                    output.append(b",")?;
                    output.indent(Some(6))?;
                    output.append(b"\"col\": ")?;
                    output.scalar(&expression.location.col)?;
                    output.indent(Some(5))?;
                    output.append(b"}")?;
                    output.indent(Some(4))?;
                    output.append(b"}")?;
                }
            }
        }
        String::from_utf8(output.bytes)
            .map_err(anyhow::Error::new)
            .map_err(E::from)
    }
}

pub(crate) fn query_results_to_json(results: &QueryResults) -> Result<String> {
    Value::json_frames_with_checkpoint(JsonFrame::QueryResults(results), &mut || {
        crate::utils::limits::enforce_memory_limit().map_err(anyhow::Error::new)
    })
}

enum DebugFrame<'a> {
    Value(&'a Value),
    Array(ArrayIter<'a>, bool),
    Set(set::Iter<'a>, bool),
    Object(Iter<'a>, bool),
    Text(&'static str),
    EndTuple,
}

fn debug_indent(f: &mut fmt::Formatter<'_>, depth: usize) -> fmt::Result {
    for _ in 0..depth {
        f.write_str("    ")?;
    }
    Ok(())
}

fn debug_leaf(
    name: &str,
    value: &dyn fmt::Debug,
    depth: usize,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    struct Leaf<'a>(&'a str, &'a dyn fmt::Debug);
    impl fmt::Debug for Leaf<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple(self.0).field(self.1).finish()
        }
    }
    if !f.alternate() {
        return fmt::Debug::fmt(&Leaf(name, value), f);
    }
    let text = format!("{:#?}", Leaf(name, value));
    for (index, line) in text.split('\n').enumerate() {
        if index != 0 {
            f.write_str("\n")?;
            debug_indent(f, depth)?;
        }
        f.write_str(line)?;
    }
    Ok(())
}

fn debug_values(first: DebugFrame<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let pretty = f.alternate();
    let mut pending = vec![(first, 0_usize)];
    while let Some((frame, depth)) = pending.pop() {
        match frame {
            DebugFrame::Value(value) => match value {
                Value::Null => f.write_str("Null")?,
                Value::Undefined => f.write_str("Undefined")?,
                Value::Bool(v) => debug_leaf("Bool", v, depth, f)?,
                Value::Number(v) => debug_leaf("Number", v, depth, f)?,
                Value::String(v) => debug_leaf("String", v, depth, f)?,
                Value::Array(a) => {
                    f.write_str("Array(")?;
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::EndTuple, depth));
                    pending.push((DebugFrame::Array(a.iter(), true), child_depth));
                }
                Value::Set(s) => {
                    f.write_str("Set(")?;
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::EndTuple, depth));
                    pending.push((DebugFrame::Set(s.iter_sorted(), true), child_depth));
                }
                Value::Object(o) => {
                    f.write_str("Object(")?;
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::EndTuple, depth));
                    pending.push((DebugFrame::Object(o.iter_sorted(), true), child_depth));
                }
            },
            DebugFrame::Array(mut iter, first) => {
                if first {
                    f.write_str("[")?;
                }
                if let Some(value) = iter.next() {
                    if !first {
                        f.write_str(if pretty { "," } else { ", " })?;
                    }
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::Array(iter, false), depth));
                    pending.push((DebugFrame::Value(value), child_depth));
                } else {
                    if pretty && !first {
                        f.write_str(",\n")?;
                        debug_indent(f, depth)?;
                    }
                    f.write_str("]")?;
                }
            }
            DebugFrame::Set(mut iter, first) => {
                if first {
                    f.write_str("{")?;
                }
                if let Some(value) = iter.next() {
                    if !first {
                        f.write_str(if pretty { "," } else { ", " })?;
                    }
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::Set(iter, false), depth));
                    pending.push((DebugFrame::Value(value), child_depth));
                } else {
                    if pretty && !first {
                        f.write_str(",\n")?;
                        debug_indent(f, depth)?;
                    }
                    f.write_str("}")?;
                }
            }
            DebugFrame::Object(mut iter, first) => {
                if first {
                    f.write_str("{")?;
                }
                if let Some((key, value)) = iter.next() {
                    if !first {
                        f.write_str(if pretty { "," } else { ", " })?;
                    }
                    let child_depth = depth.saturating_add(1);
                    if pretty {
                        f.write_str("\n")?;
                        debug_indent(f, child_depth)?;
                    }
                    pending.push((DebugFrame::Object(iter, false), depth));
                    pending.push((DebugFrame::Value(value), child_depth));
                    pending.push((DebugFrame::Text(": "), child_depth));
                    pending.push((DebugFrame::Value(key), child_depth));
                } else {
                    if pretty && !first {
                        f.write_str(",\n")?;
                        debug_indent(f, depth)?;
                    }
                    f.write_str("}")?;
                }
            }
            DebugFrame::Text(text) => f.write_str(text)?,
            DebugFrame::EndTuple => {
                if pretty {
                    f.write_str(",\n")?;
                    debug_indent(f, depth)?;
                }
                f.write_str(")")?;
            }
        }
    }
    Ok(())
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_values(DebugFrame::Value(self), f)
    }
}

#[inline]
fn enforce_limit_anyhow() -> Result<()> {
    crate::utils::limits::check_memory_limit_if_needed().map_err(|err| anyhow!(err))
}

#[inline]
fn enforce_limit_for<E: DeError>() -> core::result::Result<(), E> {
    crate::utils::limits::check_memory_limit_if_needed().map_err(|err| {
        #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
        record_resume_deserialization_limit_error(err);
        E::custom(err.to_string())
    })
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
#[derive(Clone, Copy)]
struct ResumeDeserializationLimitErrorCaptureState {
    active: bool,
    error: Option<crate::utils::limits::LimitError>,
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
std::thread_local! {
    static RESUME_DESERIALIZATION_LIMIT_ERROR_CAPTURE: Cell<ResumeDeserializationLimitErrorCaptureState> =
        const {
            Cell::new(ResumeDeserializationLimitErrorCaptureState {
                active: false,
                error: None,
            })
        };
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
struct ResumeDeserializationLimitErrorCapture {
    previous: ResumeDeserializationLimitErrorCaptureState,
    _thread_bound: PhantomData<alloc::rc::Rc<()>>,
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
impl ResumeDeserializationLimitErrorCapture {
    fn new() -> Self {
        let previous = RESUME_DESERIALIZATION_LIMIT_ERROR_CAPTURE.with(|capture| {
            let previous = capture.get();
            capture.set(ResumeDeserializationLimitErrorCaptureState {
                active: true,
                error: None,
            });
            previous
        });
        Self {
            previous,
            _thread_bound: PhantomData,
        }
    }

    fn take(_capture: &Self) -> Option<crate::utils::limits::LimitError> {
        RESUME_DESERIALIZATION_LIMIT_ERROR_CAPTURE.with(|capture| {
            let mut state = capture.get();
            let error = state.error.take();
            capture.set(state);
            error
        })
    }
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
impl Drop for ResumeDeserializationLimitErrorCapture {
    fn drop(&mut self) {
        RESUME_DESERIALIZATION_LIMIT_ERROR_CAPTURE.with(|capture| capture.set(self.previous));
    }
}

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
fn record_resume_deserialization_limit_error(error: crate::utils::limits::LimitError) {
    RESUME_DESERIALIZATION_LIMIT_ERROR_CAPTURE.with(|capture| {
        let mut state = capture.get();
        if state.active && state.error.is_none() {
            state.error = Some(error);
            capture.set(state);
        }
    });
}

const MAX_SERIALIZATION_CONTAINERS: usize = 64;

pub(crate) struct SerializeWithBudget<'a, T> {
    value: &'a T,
    remaining: usize,
    limit_error: Option<&'a core::cell::Cell<Option<crate::LimitError>>>,
}

fn serialization_child_budget<E: serde::ser::Error>(
    remaining: usize,
    limit_error: Option<&core::cell::Cell<Option<crate::LimitError>>>,
) -> Result<usize, E> {
    remaining.checked_sub(1).ok_or_else(|| {
        let error = crate::LimitError::SerializationDepthExceeded {
            limit: MAX_SERIALIZATION_CONTAINERS,
        };
        if let Some(witness) = limit_error {
            if witness.get().is_none() {
                witness.set(Some(error));
            }
        }
        E::custom(error)
    })
}

// Serde's custom errors erase their source type. Keep a per-call witness so
// builtins can restore resource-error identity without parsing error strings.
pub(crate) fn serialize_with_limits<T, E>(
    value: &Value,
    serialize: impl FnOnce(&SerializeWithBudget<'_, Value>) -> Result<T, E>,
) -> Result<T>
where
    E: core::error::Error + Send + Sync + 'static,
{
    let limit_error = core::cell::Cell::new(None);
    let value = SerializeWithBudget {
        value,
        remaining: MAX_SERIALIZATION_CONTAINERS,
        limit_error: Some(&limit_error),
    };
    let result = serialize(&value);
    if let Some(error) = limit_error.get() {
        Err(anyhow!(error))
    } else {
        result.map_err(anyhow::Error::new)
    }
}

#[doc(hidden)]
impl Serialize for Value {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        SerializeWithBudget {
            value: self,
            remaining: MAX_SERIALIZATION_CONTAINERS,
            limit_error: None,
        }
        .serialize(serializer)
    }
}

impl Serialize for SerializeWithBudget<'_, Value> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.value {
            Value::Null => serializer.serialize_unit(),
            Value::Bool(b) => serializer.serialize_bool(*b),
            Value::String(s) => serializer.serialize_str(s.as_ref()),
            Value::Number(n) => n.serialize(serializer),
            Value::Array(a) => SerializeWithBudget {
                value: a.as_ref(),
                remaining: self.remaining,
                limit_error: self.limit_error,
            }
            .serialize(serializer),
            Value::Object(fields) => SerializeWithBudget {
                value: fields.as_ref(),
                remaining: self.remaining,
                limit_error: self.limit_error,
            }
            .serialize(serializer),
            Value::Set(s) => SerializeWithBudget {
                value: s.as_ref(),
                remaining: self.remaining,
                limit_error: self.limit_error,
            }
            .serialize(serializer),

            // display undefined as a special string
            Value::Undefined => serializer.serialize_str("<undefined>"),
        }
    }
}

struct ValueVisitor<'a>(ValueSeed<'a>);

#[derive(Clone, Copy)]
pub(crate) struct ValueSeed<'a>(
    pub(crate) usize,
    pub(crate) Option<&'a core::cell::Cell<bool>>,
);

impl<'a> ValueSeed<'a> {
    fn child<E: de::Error>(self) -> Result<Self, E> {
        match crate::utils::depth::descend(self.0) {
            Ok(remaining) => Ok(Self(remaining, self.1)),
            Err(error) => {
                if let Some(exceeded) = self.1 {
                    exceeded.set(true);
                }
                Err(E::custom(error))
            }
        }
    }
}

impl<'de> serde::de::DeserializeSeed<'de> for ValueSeed<'_> {
    type Value = Value;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Value, D::Error> {
        deserializer.deserialize_any(ValueVisitor(self))
    }
}

impl<'de> Visitor<'de> for ValueVisitor<'_> {
    type Value = Value;

    fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        formatter.write_str("a value")
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::Null)
    }

    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::Bool(v))
    }

    fn visit_none<E>(self) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::Null)
    }

    fn visit_some<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        use serde::de::DeserializeSeed as _;
        self.0.child::<D::Error>()?.deserialize(deserializer)
    }

    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::from(v))
    }

    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::from(v))
    }

    fn visit_u128<E>(self, v: u128) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::from(v))
    }

    fn visit_i128<E>(self, v: i128) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::from(v))
    }

    fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        // A non-finite float in the domain makes the Ord-backed containers disagree with
        // `==`: a Set orders NaN as a single element (`count({nan, nan}) == 1`) while
        // `NaN == NaN` is false, and no JSON representation exists for it. OPA rejects
        // non-finite at every boundary, so reject it where a document enters the domain.
        if !v.is_finite() {
            return Err(de::Error::custom(format!(
                "invalid non-finite number in input: {v}"
            )));
        }
        Ok(Value::from(Number::from(v)))
    }

    fn visit_str<E>(self, s: &str) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::String(s.to_string().into()))
    }

    fn visit_string<E>(self, s: String) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Value::String(s.into()))
    }

    fn visit_seq<V>(self, mut visitor: V) -> Result<Self::Value, V::Error>
    where
        V: SeqAccess<'de>,
    {
        let seed = self.0.child::<V::Error>()?;
        let mut arr = vec![];
        while let Some(v) = visitor.next_element_seed(seed)? {
            arr.push(v);
            // Enforce allocator limit while expanding a deserialized array.
            enforce_limit_for::<V::Error>()?;
        }
        Ok(Value::from(arr))
    }

    fn visit_map<V>(self, mut visitor: V) -> Result<Self::Value, V::Error>
    where
        V: MapAccess<'de>,
    {
        if self.0 .0 == 0 {
            if let Some(exceeded) = self.0 .1 {
                exceeded.set(true);
            }
            // serde_json presents arbitrary-precision numeric scalars as a
            // private one-field map. Read only scalar callbacks at this boundary.
            if visitor.next_key::<String>()?.as_deref() == Some("$serde_json::private::Number") {
                let text = visitor.next_value::<String>()?;
                let number = Number::from_str(&text)
                    .map_err(|_| V::Error::custom("failed to read big number"))?;
                if let Some(exceeded) = self.0 .1 {
                    exceeded.set(false);
                }
                return Ok(Value::from(number));
            }
            return Err(V::Error::custom(crate::utils::depth::DepthExceeded(
                crate::utils::depth::MAX_DEPTH,
            )));
        }
        let seed = self.0.child::<V::Error>()?;
        if let Some((key, value)) = visitor.next_entry_seed(seed, seed)? {
            if let (Value::String(k), Value::String(v)) = (&key, &value) {
                if k.as_ref() == "$serde_json::private::Number" {
                    match Number::from_str(v) {
                        Ok(n) => return Ok(Value::from(n)),
                        _ => return Err(de::Error::custom("failed to read big number")),
                    }
                }
            }
            let mut map = BTreeMap::new();
            map.insert(intern_object_key(key), value);
            // Enforce allocator limit while expanding a deserialized object.
            enforce_limit_for::<V::Error>()?;
            while let Some((key, value)) = visitor.next_entry_seed(seed, seed)? {
                map.insert(intern_object_key(key), value);
                // Enforce allocator limit while expanding a deserialized object.
                enforce_limit_for::<V::Error>()?;
            }
            let value = Value::from(map);
            // The freeze into compact object storage allocates after the final map insert.
            // Re-check fallible deserialization paths so allocator-limit builds observe it.
            enforce_limit_for::<V::Error>()?;
            Ok(value)
        } else {
            Ok(Value::new_object())
        }
    }
}

/// Key-only interning hook for the JSON deserialization hot path (see
/// [`crate::value::interning`]). No-op when no interning session is installed
/// or when built without the `std` feature.
#[cfg(feature = "std")]
fn intern_object_key(key: Value) -> Value {
    match key {
        Value::String(rc) => Value::String(interning::intern_key(rc)),
        other => other,
    }
}

/// No-op key hook for builds without the `std` feature (no interning table).
#[cfg(not(feature = "std"))]
const fn intern_object_key(key: Value) -> Value {
    key
}

#[doc(hidden)]
impl<'de> Deserialize<'de> for Value {
    fn deserialize<D>(deserializer: D) -> Result<Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        use serde::de::DeserializeSeed as _;
        ValueSeed(crate::utils::depth::MAX_DEPTH, None).deserialize(deserializer)
    }
}

impl fmt::Display for Value {
    /// Display a value.
    ///
    /// A value is displayed as compact JSON.
    /// If JSON serialization fails, an explicit serialization diagnostic is displayed.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from("hello");
    /// assert_eq!(format!("{v}"), "\"hello\"");
    /// # Ok(())
    /// # }
    /// ```
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.json_string(false) {
            Ok(s) => write!(f, "{s}"),
            Err(e) => write!(f, "<value cannot be serialized: {e}>"),
        }
    }
}

#[verus_verify]
impl Value {
    /// Create an empty [`Value::Array`]
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let obj = Value::new_array();
    /// assert_eq!(obj.as_array().expect("not an array").len(), 0);
    /// # Ok(())
    /// # }
    /// ```
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Array(Seq::empty()),
    )]
    pub fn new_array() -> Value {
        proof! {
            assert(Seq::<Value>::empty().map(
                |i: int, value: Value| value@,
            ) =~= Seq::<ValueView>::empty());
        }
        Value::from(vec![])
    }

    /// Create an empty [`Value::Object`]
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let obj = Value::new_object();
    /// assert_eq!(obj.as_object().expect("not an object").len(), 0);
    /// # Ok(())
    /// # }
    /// ```
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Object(vstd::set::Set::empty()),
    )]
    pub fn new_object() -> Value {
        proof! {
            assert(vstd::map::Map::<Value, Value>::empty().dom().map(
                |key: Value| (
                    key@,
                    vstd::map::Map::<Value, Value>::empty()[key]@,
                ),
            ) =~= vstd::set::Set::<(ValueView, ValueView)>::empty());
        }
        Value::from(BTreeMap::new())
    }

    /// Create an empty [`Value::Set`]
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let obj = Value::new_set();
    /// assert_eq!(obj.as_set().expect("not a set").len(), 0);
    /// # Ok(())
    /// # }
    /// ```
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Set(vstd::set::Set::empty()),
    )]
    pub fn new_set() -> Value {
        proof! {
            assert(vstd::set::Set::<Value>::empty().map(
                |value: Value| value@,
            ) =~= vstd::set::Set::<ValueView>::empty());
        }
        Value::from(BTreeSet::new())
    }
}

pub(crate) enum ResumeJsonError {
    Malformed(anyhow::Error),
    Other(anyhow::Error),
}

impl ResumeJsonError {
    fn into_anyhow(self) -> anyhow::Error {
        match self {
            Self::Malformed(error) | Self::Other(error) => error,
        }
    }
}

impl Value {
    /// Deserialize a [`Value`] from JSON.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let json = r#"
    /// [
    ///   null, true, false,
    ///   "hello", 12345,
    ///   { "name" : "regorus" }
    /// ]"#;
    ///
    /// // Deserialize json.
    /// let value = Value::from_json_str(json)?;
    ///
    /// // Assert outer array.
    /// let array = value.as_array().expect("not an array");
    ///
    /// // Assert elements.
    /// assert_eq!(array[0], Value::Null);
    /// assert_eq!(array[1], Value::from(true));
    /// assert_eq!(array[2], Value::from(false));
    /// assert_eq!(array[3], Value::from("hello"));
    /// assert_eq!(array[4], Value::from(12345u64));
    /// let obj = array[5].as_object().expect("not an object");
    /// assert_eq!(obj.len(), 1);
    /// assert_eq!(obj.get(&Value::from("name")).expect("missing name"), &Value::from("regorus"));
    /// # Ok(())
    /// # }
    /// ```
    pub fn from_json_str(json: &str) -> Result<Value> {
        Self::parse_json_str(json, false).map_err(ResumeJsonError::into_anyhow)
    }

    #[cfg(all(feature = "rvm", feature = "allocator-memory-limits", not(miri)))]
    pub(crate) fn from_json_str_for_resume(
        json: &str,
    ) -> core::result::Result<Value, ResumeJsonError> {
        Self::parse_json_str(json, true)
    }

    fn parse_json_str(
        json: &str,
        keep_malformed_retryable: bool,
    ) -> core::result::Result<Value, ResumeJsonError> {
        // Intern object keys for the duration of the parse: a homogeneous array
        // of N objects sharing K keys allocates K key strings instead of N * K.
        #[cfg(feature = "std")]
        let _guard = interning::InternGuard::install();
        #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
        let limit_error_capture =
            keep_malformed_retryable.then(ResumeDeserializationLimitErrorCapture::new);
        use serde::de::DeserializeSeed as _;
        let exceeded = core::cell::Cell::new(false);
        let mut deserializer = serde_json::Deserializer::from_str(json);
        let decoded = ValueSeed(crate::utils::depth::MAX_DEPTH, Some(&exceeded))
            .deserialize(&mut deserializer)
            .and_then(|value| deserializer.end().map(|()| value));
        match decoded {
            Ok(value) => Ok(value),
            Err(err) => {
                if exceeded.get() {
                    return Err(ResumeJsonError::Other(
                        crate::utils::depth::DepthExceeded(crate::utils::depth::MAX_DEPTH).into(),
                    ));
                }
                if keep_malformed_retryable
                    && matches!(
                        err.classify(),
                        serde_json::error::Category::Syntax | serde_json::error::Category::Eof
                    )
                {
                    return Err(ResumeJsonError::Malformed(anyhow!(err)));
                }

                #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
                if let Some(limit_error) = limit_error_capture
                    .as_ref()
                    .and_then(ResumeDeserializationLimitErrorCapture::take)
                {
                    return Err(ResumeJsonError::Other(anyhow!(limit_error)));
                }

                #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
                {
                    // Re-validate allocator limits when serde parsing fails to surface LimitError.
                    match crate::utils::limits::check_global_memory_limit() {
                        Err(limit_err) => Err(ResumeJsonError::Other(anyhow!(limit_err))),
                        Ok(_) => Err(ResumeJsonError::Other(anyhow!(err))),
                    }
                }

                #[cfg(any(miri, not(feature = "allocator-memory-limits")))]
                {
                    Err(ResumeJsonError::Other(anyhow!(err)))
                }
            }
        }
    }

    /// Deserialize a [`Value`] from a file containing JSON.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let value = Value::from_json_file("tests/aci/input.json")?;
    ///
    /// // Convert the value back to json.
    /// let json_str = value.to_json_str()?;
    ///
    /// assert_eq!(json_str.trim(),
    ///            std::fs::read_to_string("tests/aci/input.json")?.trim().replace("\r\n", "\n"));
    /// # Ok(())
    /// # }
    /// ```
    #[cfg(feature = "std")]
    #[cfg_attr(docsrs, doc(cfg(feature = "std")))]
    pub fn from_json_file<P: AsRef<std::path::Path>>(path: P) -> Result<Value> {
        match std::fs::read_to_string(&path) {
            Ok(c) => Self::from_json_str(c.as_str()),
            Err(e) => bail!("Failed to read {}. {e}", path.as_ref().display()),
        }
    }

    /// Serialize a value to JSON.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let value = Value::from_json_file("tests/aci/input.json")?;
    ///
    /// // Convert the value back to json.
    /// let json_str = value.to_json_str()?;
    ///
    /// assert_eq!(json_str.trim(),
    ///            std::fs::read_to_string("tests/aci/input.json")?.trim().replace("\r\n", "\n"));
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// Sets are serialized as arrays.
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeSet;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut set = BTreeSet::new();
    /// set.insert(Value::from("Hello"));
    /// set.insert(Value::from(1u64));
    ///
    /// let set_value = Value::from(set);
    ///
    /// assert_eq!(
    ///  set_value.to_json_str()?,
    ///  r#"
    ///[
    ///   1,
    ///   "Hello"
    ///]"#.trim());
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// Non string keys of objects are serialized to json first and the serialized string representation
    /// is emitted as the key.
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeMap;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut obj = BTreeMap::new();
    /// obj.insert(Value::from("Hello"), Value::from("World"));
    /// obj.insert(Value::from([Value::from(1u64)].to_vec()), Value::Null);
    ///
    /// let obj_value = Value::from(obj);
    ///
    /// assert_eq!(
    ///  obj_value.to_json_str()?,
    ///  r#"
    ///{
    ///   "Hello": "World",
    ///   "[1]": null
    ///}"#.trim());
    /// # Ok(())
    /// # }
    /// ```
    pub fn to_json_str(&self) -> Result<String> {
        self.json_string(true)
    }

    /// Serialize a value as compact JSON using iterative traversal.
    ///
    /// Unlike generic Serde serialization, this has no container nesting budget.
    /// Resource failures are returned as errors rather than Display diagnostics.
    pub fn to_json_str_compact(&self) -> Result<String> {
        self.json_string(false)
    }

    #[cfg(all(feature = "rvm", feature = "allocator-memory-limits", not(miri)))]
    pub(crate) fn to_json_str_with_checkpoint<E: From<anyhow::Error>>(
        &self,
        checkpoint: &mut dyn FnMut() -> core::result::Result<(), E>,
    ) -> core::result::Result<String, E> {
        self.json_string_with_checkpoint(true, checkpoint)
    }

    /// Deserialize a value from YAML.
    /// Note: Deserialization from YAML does not support arbitrary precision numbers.
    #[cfg(feature = "yaml")]
    #[cfg_attr(docsrs, doc(cfg(feature = "std")))]
    pub fn from_yaml_str(yaml: &str) -> Result<Value> {
        use serde::de::DeserializeSeed as _;
        let exceeded = core::cell::Cell::new(false);
        let result = ValueSeed(crate::utils::depth::MAX_DEPTH, Some(&exceeded))
            .deserialize(yaml_serde::Deserializer::from_str(yaml));
        if exceeded.get() {
            return Err(crate::utils::depth::DepthExceeded(crate::utils::depth::MAX_DEPTH).into());
        }
        result.map_err(|err| anyhow::anyhow!("Failed to parse YAML: {}", err))
    }

    /// Deserialize a value from a file containing YAML.
    /// Note: Deserialization from YAML does not support arbitrary precision numbers.
    #[cfg(feature = "std")]
    #[cfg(feature = "yaml")]
    #[cfg_attr(docsrs, doc(cfg(feature = "std")))]
    #[cfg_attr(docsrs, doc(cfg(feature = "yaml")))]
    pub fn from_yaml_file(path: &String) -> Result<Value> {
        match std::fs::read_to_string(path) {
            Ok(c) => Self::from_yaml_str(c.as_str()),
            Err(e) => bail!("Failed to read {path}. {e}"),
        }
    }
}

#[verus_verify]
impl From<bool> for Value {
    /// Create a [`Value::Bool`] from `bool`.
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeSet;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(Value::from(true), Value::Bool(true));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == b.into_value_view(),
    )]
    fn from(b: bool) -> Self {
        Value::Bool(b)
    }
}

#[verus_verify]
impl From<String> for Value {
    /// Create a [`Value::String`] from `string`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(Value::from("Hello".to_string()), Value::String("Hello".into()));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == s.into_value_view(),
    )]
    fn from(s: String) -> Self {
        Value::String(s.into())
    }
}

#[verus_verify]
impl From<&str> for Value {
    /// Create a [`Value::String`] from `&str`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(Value::from("Hello"), Value::String("Hello".into()));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == s.into_value_view(),
    )]
    fn from(s: &str) -> Self {
        Value::String(s.into())
    }
}

#[verus_verify]
impl From<u128> for Value {
    /// Create a [`Value::Number`] from `u128`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(340_282_366_920_938_463_463_374_607_431_768_211_455u128).as_u128()?,
    ///   340_282_366_920_938_463_463_374_607_431_768_211_455u128);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: u128) -> Self {
        Value::Number(Number::from(n))
    }
}

#[verus_verify]
impl From<i128> for Value {
    /// Create a [`Value::Number`] from `i128`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(-170141183460469231731687303715884105728i128).as_i128()?,
    ///   -170141183460469231731687303715884105728i128);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: i128) -> Self {
        Value::Number(Number::from(n))
    }
}

#[verus_verify]
impl From<u64> for Value {
    /// Create a [`Value::Number`] from `u64`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(0u64),
    ///   Value::from_json_str("0")?);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: u64) -> Self {
        Value::Number(Number::from(n))
    }
}

#[verus_verify]
impl From<i64> for Value {
    /// Create a [`Value::Number`] from `i64`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(0i64),
    ///   Value::from_json_str("0")?);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: i64) -> Self {
        Value::Number(Number::from(n))
    }
}

#[verus_verify]
impl From<u32> for Value {
    /// Create a [`Value::Number`] from `u32`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(0u32),
    ///   Value::from_json_str("0")?);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: u32) -> Self {
        Value::Number(Number::from(n as u64))
    }
}

#[verus_verify]
impl From<i32> for Value {
    /// Create a [`Value::Number`] from `i32`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(0i32),
    ///   Value::from_json_str("0")?);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: i32) -> Self {
        Value::Number(Number::from(n as i64))
    }
}

#[verus_verify]
impl From<f64> for Value {
    /// Create a [`Value::Number`] from `f64`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(3.5f64),
    ///   Value::from_numeric_string("3.5")?);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// [`Value::Number`] stores floating-point values as `f64`, so it inherits the same
    /// ~15-digit precision limit. Adding additional digits to either the literal or a parsed
    /// numeric string causes both to round to the same `f64` value.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let from_float = Value::from(3.141592653589793238462f64);
    /// let from_string = Value::from_numeric_string("3.141592653589793238462")?;
    /// assert_eq!(from_float, from_string);
    ///
    /// // All representations round to approximately 15 digits.
    /// assert_eq!(
    ///   from_float,
    ///   Value::from_numeric_string("3.141592653589793")?);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// If additional precision is required, keep the raw data as strings or use an external
    /// arbitrary-precision numeric type before converting it into [`Value`].
    ///
    /// `NaN` and `±Inf` produce [`Value::Null`] instead of a [`Value::Number`]. This conversion
    /// cannot report an error, and a non-finite number in the domain is worse than no value: the
    /// `Ord`-backed containers collapse NaN keys (`count({nan, nan}) == 1`) while `==` reports
    /// `NaN != NaN`, and such a number has no JSON representation. `Null` is chosen over
    /// [`Value::Undefined`] because it is a defined, JSON-representable value: a policy guard such
    /// as `allow if not input.x` fails closed for `null` but fails **open** for `Undefined` (the
    /// corrupt value behaves like missing data). Ingress that can fail - [`Value::from_json_str`],
    /// [`Value::from_yaml_str`], [`Value::from_numeric_string`] - rejects non-finite text with an
    /// error, as OPA does. Rust code can still bypass this conversion by explicitly constructing
    /// the public `Value::Number` variant with an inferred internal number; callers must not use
    /// that route to inject non-finite values.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(Value::from(f64::NAN), Value::Null);
    /// assert_eq!(Value::from(f64::INFINITY), Value::Null);
    /// assert_eq!(Value::from(f64::NEG_INFINITY), Value::Null);
    /// # Ok(())
    /// # }
    /// ```
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: f64) -> Self {
        if !n.is_finite() {
            return Value::Null;
        }
        Value::Number(Number::from(n))
    }
}

impl From<serde_json::Value> for Value {
    /// Create a [`Value`] from [`serde_json::Value`].
    ///
    /// Containers are traversed iteratively; numeric scalars retain Serde's
    /// integer or floating-point interpretation without a text round-trip.
    ///
    /// Returns [`Value::Undefined`] in case of error.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let json_v = serde_json::json!({ "x":10, "y": 20 });
    /// let v = Value::from(json_v);
    ///
    /// assert_eq!(v["x"].as_u64()?, 10);
    /// assert_eq!(v["y"].as_u64()?, 20);
    /// # Ok(())
    /// # }
    fn from(v: serde_json::Value) -> Self {
        dom::convert(dom::Dom::Json(v))
    }
}

#[cfg(feature = "yaml")]
#[cfg_attr(docsrs, doc(cfg(feature = "yaml")))]
impl From<yaml_serde::Value> for Value {
    /// Create a [`Value`] from [`yaml_serde::Value`].
    ///
    /// Containers are traversed iteratively; numeric scalars retain Serde's
    /// integer or floating-point interpretation without a text round-trip.
    ///
    /// Returns [`Value::Undefined`] in case of error.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let yaml = "
    ///   x: 10
    ///   y: 20
    /// ";
    /// let yaml_v : yaml_serde::Value = yaml_serde::from_str(&yaml).unwrap();
    /// let v = Value::from(yaml_v);
    ///
    /// assert_eq!(v["x"].as_u64()?, 10);
    /// assert_eq!(v["y"].as_u64()?, 20);
    /// # Ok(())
    /// # }
    fn from(v: yaml_serde::Value) -> Self {
        dom::convert(dom::Dom::Yaml(v))
    }
}

impl Value {
    /// Create a [`Value::Number`] from a string containing numeric representation of a number.
    ///
    /// This is the preferred way for creating arbitrary precision numbers.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from_numeric_string("3.14159265358979323846264338327950288419716939937510")?;
    ///
    /// println!("{}", v.to_json_str()?);
    /// // Prints 3.1415926535897932384626433832795028841971693993751 if serde_json/arbitrary_precision feature is enabled.
    /// // Prints 3.141592653589793 if serde_json/arbitrary_precision is not enabled.
    /// # Ok(())
    /// # }
    /// ```
    pub fn from_numeric_string(s: &str) -> Result<Value> {
        Ok(Value::Number(
            Number::from_str(s).map_err(|_| anyhow!("not a valid numeric string"))?,
        ))
    }
}

#[verus_verify]
impl From<usize> for Value {
    /// Create a [`Value::Number`] from `usize`.
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// assert_eq!(
    ///   Value::from(0usize),
    ///   Value::from_json_str("0")?);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: usize) -> Self {
        Value::Number(Number::from(n))
    }
}

#[doc(hidden)]
#[verus_verify]
impl From<Number> for Value {
    #[verus_spec(result =>
        ensures
            result@ == n.into_value_view(),
    )]
    fn from(n: Number) -> Self {
        Value::Number(n)
    }
}

#[verus_verify]
impl From<Vec<Value>> for Value {
    /// Create a [`Value::Array`] from a [`Vec<Value>`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let strings = [ "Hello", "World" ];
    ///
    /// let v = Value::from(strings.iter().map(|s| Value::from(*s)).collect::<Vec<Value>>());
    /// assert_eq!(v[0], Value::from(strings[0]));
    /// assert_eq!(v[1], Value::from(strings[1]));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Array(a@.map(|i: int, value: Value| value@)),
    )]
    fn from(a: Vec<Value>) -> Self {
        Value::Array(Rc::new(Array::from(a)))
    }
}

#[verus_verify]
impl From<BTreeSet<Value>> for Value {
    /// Create a [`Value::Set`] from a [`BTreeSet<Value>`].
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeSet;
    /// # fn main() -> anyhow::Result<()> {
    /// let strings = [ "Hello", "World" ];
    /// let v = Value::from(strings
    ///            .iter()
    ///            .map(|s| Value::from(*s))
    ///            .collect::<BTreeSet<Value>>());
    ///
    /// let mut iter = v.as_set()?.iter();
    /// assert_eq!(iter.next(), Some(&Value::from(strings[0])));
    /// assert_eq!(iter.next(), Some(&Value::from(strings[1])));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Set(s@.map(|value: Value| value@)),
    )]
    fn from(s: BTreeSet<Value>) -> Self {
        Value::Set(Rc::new(Set::from(s)))
    }
}

#[verus_verify]
impl From<BTreeMap<Value, Value>> for Value {
    /// Create a [`Value::Object`] from a [`BTreeMap<Value>`].
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeMap;
    /// # fn main() -> anyhow::Result<()> {
    /// let strings = [ ("Hello", "World") ];
    /// let v = Value::from(strings
    ///            .iter()
    ///            .map(|(k,v)| (Value::from(*k), Value::from(*v)))
    ///            .collect::<BTreeMap<Value, Value>>());
    ///
    /// let mut iter = v.as_object()?.iter();
    /// assert_eq!(iter.next(), Some((&Value::from(strings[0].0), &Value::from(strings[0].1))));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            result@ == ValueView::Object(s@.dom().map(|key: Value| (key@, s@[key]@))),
    )]
    fn from(s: BTreeMap<Value, Value>) -> Self {
        Object::from(s).into_value()
    }
}

impl Value {
    pub(crate) fn from_array(a: Vec<Value>) -> Value {
        Value::from(a)
    }

    pub(crate) fn from_set(s: BTreeSet<Value>) -> Value {
        Value::from(s)
    }

    pub(crate) fn from_map(m: BTreeMap<Value, Value>) -> Value {
        Value::from(m)
    }

    pub(crate) fn is_empty_object(&self) -> bool {
        self == &Value::new_object()
    }
}

#[verus_verify]
impl Value {
    /// Cast value to [`& bool`] if [`Value::Bool`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(true);
    /// assert_eq!(v.as_bool()?, &true);
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Bool(b) => result matches Ok(value) && *value == b,
                _ => result is Err,
            },
    )]
    pub fn as_bool(&self) -> Result<&bool> {
        match self {
            Value::Bool(b) => Ok(b),
            _ => Err(anyhow!("not a bool")),
        }
    }

    /// Cast value to [`&mut bool`] if [`Value::Bool`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut v = Value::from(true);
    /// *v.as_bool_mut()? = false;
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::Bool(b) => {
                    &&& result matches Ok(value) && *value == b
                    &&& final(self)@ == ValueView::Bool(*final(result->Ok_0))
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_bool_mut(&mut self) -> Result<&mut bool> {
        match self {
            Value::Bool(b) => Ok(b),
            _ => Err(anyhow!("not a bool")),
        }
    }

    /// Cast value to [`& u128`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a u128.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(10);
    /// assert_eq!(v.as_u128()?, 10u128);
    ///
    /// let v = Value::from(-10);
    /// assert!(v.as_u128().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@.integer(IntegerConversion::U128) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_u128(&self) -> Result<u128> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_u128() {
                    return Ok(n);
                }
                bail!("not a u128");
            }
            _ => Err(anyhow!("not a u128")),
        }
    }

    /// Cast value to [`& i128`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i128.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_i128()?, -10i128);
    ///
    /// let v = Value::from_numeric_string("11111111111111111111111111111111111111111111111111")?;
    /// assert!(v.as_i128().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@.integer(IntegerConversion::I128) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_i128(&self) -> Result<i128> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_i128() {
                    return Ok(n);
                }
                bail!("not a i128");
            }
            _ => Err(anyhow!("not a i128")),
        }
    }

    /// Cast value to [`& u64`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a u64.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(10);
    /// assert_eq!(v.as_u64()?, 10u64);
    ///
    /// let v = Value::from(-10);
    /// assert!(v.as_u64().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@.integer(IntegerConversion::U64) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_u64(&self) -> Result<u64> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_u64() {
                    return Ok(n);
                }
                bail!("not a u64");
            }
            _ => Err(anyhow!("not a u64")),
        }
    }

    /// Cast value to [`& i64`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i64.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_i64()?, -10i64);
    ///
    /// let v = Value::from(340_282_366_920_938_463_463_374_607_431_768_211_455u128);
    /// assert!(v.as_i64().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@.integer(IntegerConversion::I64) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_i64(&self) -> Result<i64> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_i64() {
                    return Ok(n);
                }
                bail!("not an i64");
            }
            _ => Err(anyhow!("not an i64")),
        }
    }

    /// Cast value to [`& u32`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a u32.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(10);
    /// assert_eq!(v.as_u32()?, 10u32);
    ///
    /// let v = Value::from(-10);
    /// assert!(v.as_u32().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::U64), 0, u32::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_u32(&self) -> Result<u32> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_u64() {
                    if let Ok(v) = u32::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not a u32");
            }
            _ => Err(anyhow!("not a u32")),
        }
    }

    /// Cast value to [`& i32`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i32.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_i32()?, -10i32);
    ///
    /// let v = Value::from(2_147_483_648i64);
    /// assert!(v.as_i32().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::I64), i32::MIN as int, i32::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_i32(&self) -> Result<i32> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_i64() {
                    if let Ok(v) = i32::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not an i32");
            }
            _ => Err(anyhow!("not an i32")),
        }
    }

    /// Cast value to [`& u16`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a u16.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(10);
    /// assert_eq!(v.as_u16()?, 10u16);
    ///
    /// let v = Value::from(-10);
    /// assert!(v.as_u16().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::U64), 0, u16::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_u16(&self) -> Result<u16> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_u64() {
                    if let Ok(v) = u16::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not a u16");
            }
            _ => Err(anyhow!("not a u16")),
        }
    }

    /// Cast value to [`& i16`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i16.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_i16()?, -10i16);
    ///
    /// let v = Value::from(32768i64);
    /// assert!(v.as_i16().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::I64), i16::MIN as int, i16::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_i16(&self) -> Result<i16> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_i64() {
                    if let Ok(v) = i16::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not an i16");
            }
            _ => Err(anyhow!("not an i16")),
        }
    }

    /// Cast value to [`& u8`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a u8.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(10);
    /// assert_eq!(v.as_u8()?, 10u8);
    ///
    /// let v = Value::from(-10);
    /// assert!(v.as_u8().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::U64), 0, u8::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_u8(&self) -> Result<u8> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_u64() {
                    if let Ok(v) = u8::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not a u8");
            }
            _ => Err(anyhow!("not a u8")),
        }
    }

    /// Cast value to [`& i8`] if [`Value::Number`].
    ///
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i8.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_i8()?, -10i8);
    ///
    /// let v = Value::from(128);
    /// assert!(v.as_i8().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match narrow_integer(self@.integer(IntegerConversion::I64), i8::MIN as int, i8::MAX as int) {
                Some(n) => result matches Ok(value) && value as int == n,
                None => result is Err,
            },
    )]
    pub fn as_i8(&self) -> Result<i8> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_i64() {
                    if let Ok(v) = i8::try_from(n) {
                        return Ok(v);
                    }
                }
                bail!("not an i8");
            }
            _ => Err(anyhow!("not an i8")),
        }
    }

    /// Cast value to [`& f64`] if [`Value::Number`].
    /// Error is raised if the value is not a number or if the numeric value
    /// does not fit in a i64.
    ///
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(-10);
    /// assert_eq!(v.as_f64()?, -10f64);
    ///
    /// let v = Value::from(340_282_366_920_938_463_463_374_607_431_768_211_455u128);
    /// assert!(v.as_i64().is_err());
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Number(number) => match (number, result) {
                    (NumberView::Float(f), Ok(value)) => f.is_finite_spec() && value == f,
                    (NumberView::Float(f), Err(_)) => !f.is_finite_spec(),
                    (NumberView::Integer(n), Ok(value)) => {
                        &&& -9_007_199_254_740_992 <= n <= 9_007_199_254_740_992
                        &&& number.to_f64_lossy_ensures(value)
                    },
                    // NumberView merges primitive and BigInt representations, which
                    // legitimately differ at +/-2^53.
                    (NumberView::Integer(n), Err(_)) =>
                        n <= -9_007_199_254_740_992 || 9_007_199_254_740_992 <= n,
                },
                _ => result is Err,
            },
    )]
    pub fn as_f64(&self) -> Result<f64> {
        match self {
            Value::Number(b) => {
                if let Some(n) = b.as_f64() {
                    return Ok(n);
                }
                bail!("not a f64");
            }
            _ => Err(anyhow!("not a f64")),
        }
    }

    /// Cast value to [`& Rc<str>`] if [`Value::String`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from("Hello");
    /// assert_eq!(v.as_string()?.as_ref(), "Hello");
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::String(s) => result matches Ok(value) && value@ == s,
                _ => result is Err,
            },
    )]
    pub fn as_string(&self) -> Result<&Rc<str>> {
        match self {
            Value::String(s) => Ok(s),
            _ => Err(anyhow!("not a string")),
        }
    }

    /// Cast value to [`&mut Rc<str>`] if [`Value::String`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut v = Value::from("Hello");
    /// *v.as_string_mut()? = "World".into();
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::String(s) => {
                    &&& result matches Ok(value) && value@ == s
                    &&& final(self)@ == ValueView::String(final(result->Ok_0)@)
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_string_mut(&mut self) -> Result<&mut Rc<str>> {
        match self {
            Value::String(s) => Ok(s),
            _ => Err(anyhow!("not a string")),
        }
    }

    #[doc(hidden)]
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Number(n) => result matches Ok(value) && value@ == n,
                _ => result is Err,
            },
    )]
    pub fn as_number(&self) -> Result<&Number> {
        match self {
            Value::Number(n) => Ok(n),
            _ => Err(anyhow!("not a number")),
        }
    }

    #[doc(hidden)]
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::Number(n) => {
                    &&& result matches Ok(value) && value@ == n
                    &&& final(self)@ == ValueView::Number(final(result->Ok_0)@)
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_number_mut(&mut self) -> Result<&mut Number> {
        match self {
            Value::Number(n) => Ok(n),
            _ => Err(anyhow!("not a number")),
        }
    }

    /// Cast value to [`&Array`] if [`Value::Array`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from([Value::from("Hello")].to_vec());
    /// assert_eq!(v.as_array()?[0], Value::from("Hello"));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Array(array) =>
                    result matches Ok(value) && value@ == array,
                _ => result is Err,
            },
    )]
    pub fn as_array(&self) -> Result<&Array> {
        match self {
            Value::Array(a) => Ok(a),
            _ => Err(anyhow!("not an array")),
        }
    }

    /// Cast value to [`&mut Array`] if [`Value::Array`].
    /// ```
    /// # use regorus::*;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut v = Value::from([Value::from("Hello")].to_vec());
    /// v.as_array_mut()?.push(Value::from("World"));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::Array(array) => {
                    &&& result matches Ok(value) && value@ == array
                    &&& final(self)@ == ValueView::Array(final(result->Ok_0)@)
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_array_mut(&mut self) -> Result<&mut Array> {
        match self {
            Value::Array(a) => Ok(Rc::make_mut(a)),
            _ => Err(anyhow!("not an array")),
        }
    }

    /// Cast value to [`&Set`] if [`Value::Set`].
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeSet;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(
    ///    [Value::from("Hello")]
    ///        .iter()
    ///        .cloned()
    ///        .collect::<BTreeSet<Value>>(),
    /// );
    /// assert_eq!(v.as_set()?.first(), Some(&Value::from("Hello")));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Set(set) =>
                    result matches Ok(value) && value@ == set,
                _ => result is Err,
            },
    )]
    pub fn as_set(&self) -> Result<&Set> {
        match self {
            Value::Set(s) => Ok(s),
            _ => Err(anyhow!("not a set")),
        }
    }

    /// Cast value to [`&mut Set`] if [`Value::Set`].
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeSet;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut v = Value::from(
    ///    [Value::from("Hello")]
    ///        .iter()
    ///        .cloned()
    ///        .collect::<BTreeSet<Value>>(),
    /// );
    /// v.as_set_mut()?.insert(Value::from("World"));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::Set(set) => {
                    &&& result matches Ok(value) && value@ == set
                    &&& final(self)@ == ValueView::Set(final(result->Ok_0)@)
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_set_mut(&mut self) -> Result<&mut Set> {
        match self {
            Value::Set(s) => Ok(Rc::make_mut(s)),
            _ => Err(anyhow!("not a set")),
        }
    }

    /// Cast value to [`&Object`] if [`Value::Object`].
    /// ```
    /// # use regorus::*;
    /// # use regorus::value::Object;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(
    ///    [(Value::from("Hello"), Value::from("World"))]
    ///        .iter()
    ///        .cloned()
    ///        .collect::<Object>(),
    /// );
    /// assert_eq!(
    ///    v.as_object()?.iter().next(),
    ///    Some((&Value::from("Hello"), &Value::from("World"))),
    /// );
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match self@ {
                ValueView::Object(object) =>
                    result matches Ok(value) && value@ == object,
                _ => result is Err,
            },
    )]
    pub fn as_object(&self) -> Result<&Object> {
        match self {
            Value::Object(m) => Ok(m),
            _ => Err(anyhow!("not an object")),
        }
    }

    /// Cast value to [`&mut Object`] if [`Value::Object`].
    /// ```
    /// # use regorus::*;
    /// # use regorus::value::Object;
    /// # fn main() -> anyhow::Result<()> {
    /// let mut v = Value::from(
    ///    [(Value::from("Hello"), Value::from("World"))]
    ///        .iter()
    ///        .cloned()
    ///        .collect::<Object>(),
    /// );
    /// v.as_object_mut()?.insert(Value::from("Good"), Value::from("Bye"));
    /// # Ok(())
    /// # }
    #[verus_spec(result =>
        ensures
            match old(self)@ {
                ValueView::Object(object) => {
                    &&& result matches Ok(value) && value@ == object
                    &&& final(self)@ == ValueView::Object(final(result->Ok_0)@)
                },
                _ => result is Err && final(self)@ == old(self)@,
            },
    )]
    pub fn as_object_mut(&mut self) -> Result<&mut Object> {
        match self {
            Value::Object(m) => Ok(Rc::make_mut(m)),
            _ => Err(anyhow!("not an object")),
        }
    }
}

/// Depth cap for `deep_merge`/`check_mergeable`, set at serde_json's default recursion limit.
///
/// Prevents a stack overflow from adversarially nested data — an uncatchable abort that poisons
/// every engine in an FFI process. At serde_json's limit it only backstops `Value`s built without
/// a parse-time cap: the Python/Ruby native bindings, or programmatic construction.
const MAX_MERGE_DEPTH: usize = 128;

impl Value {
    pub(crate) fn make_or_get_value_mut<'a>(&'a mut self, paths: &[&str]) -> Result<&'a mut Value> {
        if paths.is_empty() {
            return Ok(self);
        }

        let key = Value::String(paths[0].into());
        if self == &Value::Undefined {
            *self = Value::new_object();
        }
        if let Value::Object(map) = self {
            if map.get(&key).is_none() {
                Rc::make_mut(map).insert(key.clone(), Value::Undefined);
                // Enforce allocator limit while creating nested object entries.
                enforce_limit_anyhow()?;
            }
        }

        match self {
            Value::Object(map) => match Rc::make_mut(map).get_mut(&key) {
                Some(v) if paths.len() == 1 => Ok(v),
                Some(v) => Self::make_or_get_value_mut(v, &paths[1..]),
                _ => bail!("internal error: unexpected"),
            },
            Value::Undefined if paths.len() > 1 => {
                *self = Value::new_object();
                Self::make_or_get_value_mut(self, paths)
            }
            Value::Undefined => Ok(self),
            _ => bail!("internal error: make: not an selfect {self:?}"),
        }
    }

    /// Shallow-merge `new` into `self` with strict rule-output semantics.
    ///
    /// Objects merge one level deep: a key on both sides must hold the *same* value or it is a
    /// conflict; sets union; equal values are a no-op. Non-recursive by design — data documents
    /// use [`Value::deep_merge`] instead.
    pub(crate) fn merge(&mut self, mut new: Value) -> Result<()> {
        if self == &new {
            return Ok(());
        }
        match (self, &mut new) {
            (v @ Value::Undefined, _) => *v = new,
            (Value::Set(ref mut set), Value::Set(new)) => {
                // Union without deep-cloning the RHS set (see `deep_merge`).
                let dst = Rc::make_mut(set);
                match Rc::try_unwrap(core::mem::take(new)) {
                    Ok(owned) => dst.extend(owned),
                    Err(shared) => dst.extend(shared.iter().cloned()),
                }
                enforce_limit_anyhow()?;
            }
            (Value::Object(map), Value::Object(new)) => {
                for (k, v) in new.iter() {
                    match map.get(k) {
                        // Same key, different value: the rule produced two outputs for one path.
                        Some(pv) if *pv != *v => bail!(
                            "value for key `{}` generated multiple times: `{}` and `{}`",
                            k.to_json_str()?,
                            pv.to_json_str()?,
                            v.to_json_str()?,
                        ),
                        _ => {
                            Rc::make_mut(map).insert(k.clone(), v.clone());
                            enforce_limit_anyhow()?;
                        }
                    };
                }
            }
            _ => bail!("error: could not merge value"),
        };
        Ok(())
    }

    /// Recursively deep-merge `new` into `self` — the data-document merge behind [`Engine::add_data`].
    ///
    /// Objects recurse per-key, sets union, equal values are a no-op, any other differing pair
    /// conflicts. Set-union is a regorus extension (OPA data is JSON, which has no sets). Distinct
    /// from the strict, non-recursive [`Value::merge`] used for rule outputs — use deep-merge ONLY
    /// for data documents.
    ///
    /// [`Engine::add_data`]: crate::Engine::add_data
    pub(crate) fn deep_merge(&mut self, new: Value) -> Result<()> {
        self.deep_merge_at(new, 0)
    }

    /// Depth-tracked worker for [`deep_merge`](Value::deep_merge). See [`MAX_MERGE_DEPTH`].
    fn deep_merge_at(&mut self, mut new: Value, depth: usize) -> Result<()> {
        if depth >= MAX_MERGE_DEPTH {
            bail!("data merge exceeds maximum nesting depth of {MAX_MERGE_DEPTH}");
        }
        if self == &new {
            return Ok(());
        }
        match (self, &mut new) {
            (v @ Value::Undefined, _) => *v = new,
            (Value::Set(ref mut set), Value::Set(new)) => {
                // Union without deep-cloning the RHS set: move elements if uniquely owned,
                // else clone only the element handles (`Rc` bumps), never the whole `BTreeSet`.
                let dst = Rc::make_mut(set);
                match Rc::try_unwrap(core::mem::take(new)) {
                    Ok(owned) => dst.extend(owned),
                    Err(shared) => dst.extend(shared.iter().cloned()),
                }
                enforce_limit_anyhow()?;
            }
            (Value::Object(map), Value::Object(new)) => {
                // What each incoming key requires of the target map. Decided from a read-only
                // probe so a no-op or a conflict never triggers `Rc::make_mut` (and never clones
                // a shared map); `make_mut` is taken lazily, only when a key actually mutates.
                enum Step {
                    Skip,
                    Insert,
                    Recurse,
                    Conflict,
                }
                for (k, v) in new.iter() {
                    let step = match map.get(k) {
                        None => Step::Insert,
                        Some(existing) if existing == v => Step::Skip,
                        Some(existing)
                            if matches!(
                                (existing, v),
                                (Value::Object(_), Value::Object(_))
                                    | (Value::Set(_), Value::Set(_))
                            ) =>
                        {
                            Step::Recurse
                        }
                        Some(_) => Step::Conflict,
                    };
                    match step {
                        Step::Skip => {}
                        Step::Insert => {
                            Rc::make_mut(map).insert(k.clone(), v.clone());
                            enforce_limit_anyhow()?;
                        }
                        // Both sides are containers: recurse so nested objects merge rather than
                        // the subtree being replaced (OPA data-merge semantics).
                        Step::Recurse => {
                            let existing = Rc::make_mut(map).get_mut(k).ok_or_else(|| {
                                anyhow!("internal error: key vanished during merge")
                            })?;
                            existing.deep_merge_at(v.clone(), depth.saturating_add(1))?;
                        }
                        Step::Conflict => {
                            let existing = map.get(k).ok_or_else(|| {
                                anyhow!("internal error: key vanished during merge")
                            })?;
                            bail!(
                                "value for key `{}` generated multiple times: `{}` and `{}`",
                                k.to_json_str()?,
                                existing.to_json_str()?,
                                v.to_json_str()?,
                            )
                        }
                    }
                }
            }
            _ => bail!("error: could not merge value"),
        };
        Ok(())
    }

    /// Read-only check that [`deep_merge`](Value::deep_merge)-ing `other` into `self` would not
    /// conflict, without mutating the document.
    ///
    /// Lets [`Engine::add_data`] validate before merging in place. Since a conflict is the only
    /// way the default-build merge can fail and it depends only on the inputs, a passing scan
    /// guarantees the in-place `deep_merge` won't fail — avoiding the alternative of cloning the
    /// whole document into a candidate just to validate. Only overlapping keys are walked, so
    /// disjoint additions are near-free.
    ///
    /// [`Engine::add_data`]: crate::Engine::add_data
    #[cfg(not(feature = "allocator-memory-limits"))]
    pub(crate) fn check_mergeable(&self, other: &Value) -> Result<()> {
        self.check_mergeable_at(other, 0)
    }

    /// Depth-tracked worker for [`check_mergeable`](Value::check_mergeable). See [`MAX_MERGE_DEPTH`].
    #[cfg(not(feature = "allocator-memory-limits"))]
    fn check_mergeable_at(&self, other: &Value, depth: usize) -> Result<()> {
        if depth >= MAX_MERGE_DEPTH {
            bail!("data merge exceeds maximum nesting depth of {MAX_MERGE_DEPTH}");
        }
        if self == other {
            return Ok(());
        }
        match (self, other) {
            (Value::Undefined, _) => Ok(()),
            // Set union never conflicts.
            (Value::Set(_), Value::Set(_)) => Ok(()),
            (Value::Object(dst), Value::Object(src)) => {
                for (k, sv) in src.iter() {
                    // Only overlapping keys can conflict.
                    if let Some(dv) = dst.get(k) {
                        let both_mergeable = matches!(
                            (dv, sv),
                            (Value::Object(_), Value::Object(_)) | (Value::Set(_), Value::Set(_))
                        );
                        if both_mergeable {
                            dv.check_mergeable_at(sv, depth.saturating_add(1))?;
                        } else if dv != sv {
                            bail!(
                                "value for key `{}` generated multiple times: `{}` and `{}`",
                                k.to_json_str()?,
                                dv.to_json_str()?,
                                sv.to_json_str()?,
                            )
                        }
                    }
                }
                Ok(())
            }
            _ => bail!("error: could not merge value"),
        }
    }
}

impl ops::Index<&Value> for Value {
    type Output = Value;

    /// Index a [`Value`] using a [`Value`].
    ///
    /// [`Value::Undefined`] is returned
    /// - If the index not valid for the collection.
    /// - If the value being indexed is not an array, set or object.
    ///
    /// Sets can be indexed only by elements within the set.
    ///
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeMap;
    /// # fn main() -> anyhow::Result<()> {
    ///
    /// let arr = Value::from([Value::from("Hello")].to_vec());
    /// // Index an array.
    /// assert_eq!(arr[&Value::from(0)].as_string()?.as_ref(), "Hello");
    /// assert_eq!(arr[&Value::from(10)], Value::Undefined);
    ///
    /// let mut set = Value::new_set();
    /// set.as_set_mut()?.insert(Value::from(100));
    /// set.as_set_mut()?.insert(Value::from("Hello"));
    ///
    /// // Index a set.
    /// let item = Value::from("Hello");
    /// assert_eq!(&set[&item], &item);
    /// assert_eq!(&set[&Value::from(10)], &Value::Undefined);
    ///
    /// let mut obj = Value::new_object();
    /// obj.as_object_mut()?.insert(Value::from("Hello"), Value::from("World"));
    /// obj.as_object_mut()?.insert(Value::new_array(), Value::from("bye"));
    ///
    /// // Index an object.
    /// assert_eq!(&obj[Value::from("Hello")].as_string()?.as_ref(), &"World");
    /// assert_eq!(&obj[Value::from("hllo")], &Value::Undefined);
    /// // Index using non-string key.
    /// assert_eq!(&obj[&Value::new_array()].as_string()?.as_ref(), &"bye");
    ///
    /// // Index a non-collection.
    /// assert_eq!(&Value::Null[&Value::from(1)], &Value::Undefined);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// This is the preferred way of indexing a value.
    /// Since constructing a value may be a costly operation (e.g. Value::String),
    /// the caller can construct the index value once and use it many times.
    ///`
    fn index(&self, key: &Value) -> &Self::Output {
        match (self, key) {
            (Value::Object(o), _) => match &o.get(key) {
                Some(v) => v,
                _ => &Value::Undefined,
            },
            (Value::Set(s), _) => match s.get(key) {
                Some(v) => v,
                _ => &Value::Undefined,
            },
            (Value::Array(a), Value::Number(n)) => {
                match n.as_u64().and_then(|i| usize::try_from(i).ok()) {
                    Some(index) => a.get(index).unwrap_or(&Value::Undefined),
                    _ => &Value::Undefined,
                }
            }
            _ => &Value::Undefined,
        }
    }
}

impl<T> ops::Index<T> for Value
where
    Value: From<T>,
{
    type Output = Value;

    /// Index a [`Value`].
    ///
    ///
    /// A [`Value`] is constructed from the index which is then used for indexing.
    ///
    /// ```
    /// # use regorus::*;
    /// # use std::collections::BTreeMap;
    /// # fn main() -> anyhow::Result<()> {
    /// let v = Value::from(
    ///    [(Value::from("Hello"), Value::from("World")),
    ///     (Value::from(1), Value::from(2))]
    ///        .iter()
    ///        .cloned()
    ///        .collect::<BTreeMap<Value, Value>>(),
    /// );
    ///
    /// assert_eq!(&v["Hello"].as_string()?.as_ref(), &"World");
    /// assert_eq!(&v[1].as_u64()?, &2u64);
    /// # Ok(())
    /// # }
    fn index(&self, key: T) -> &Self::Output {
        &self[&Value::from(key)]
    }
}

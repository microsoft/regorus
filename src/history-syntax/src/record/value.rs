use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use vstd::prelude::*;

/// Type of a present field value.
#[verus_verify]
#[verus_verify(external_derive)]
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Str,
    Int,
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Str => "string",
            Self::Int => "int",
        })
    }
}

/// A field value in a record or a policy constant.
#[verus_verify]
#[verus_verify(external_derive)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[allow(
    clippy::derived_hash_with_manual_eq,
    reason = "Verus checks structural equality on the same variant and payload that Hash derives"
)]
#[derive(Debug, Eq, Hash)]
pub enum Value {
    Str(String),
    Int(i64),
}

#[verus_verify]
impl Clone for Value {
    #[verus_spec(result => ensures result == *self)]
    fn clone(&self) -> Self {
        match self {
            Self::Str(s) => Self::Str(s.clone()),
            Self::Int(i) => Self::Int(*i),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Str(s) => fmt::Debug::fmt(s, f),
            Self::Int(i) => fmt::Display::fmt(i, f),
        }
    }
}

#[cfg(verus_keep_ghost)]
use vstd::bytes::{
    lemma_auto_spec_u64_to_from_le_bytes, spec_u64_to_le_bytes, spec_u64_to_le_bytes_to_open,
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::convert::IntoSpec;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, encode_utf8_decode_utf8};

#[cfg(verus_keep_ghost)]
verus! {

pub enum ValueView {
    Str(Seq<char>),
    Int(i64),
}

pub open spec fn value_view(v: Value) -> ValueView {
    match v {
        Value::Str(s) => ValueView::Str(s@),
        Value::Int(i) => ValueView::Int(i),
    }
}

impl View for Value {
    type V = ValueView;
    open spec fn view(&self) -> ValueView { value_view(*self) }
}

pub open spec fn value_ty(v: ValueView) -> Ty {
    match v {
        ValueView::Str(_) => Ty::Str,
        ValueView::Int(_) => Ty::Int,
    }
}

/// One type byte followed by UTF-8 or by the eight big-endian two's complement bytes.
pub open spec fn value_bytes(v: ValueView) -> Seq<u8> {
    match v {
        ValueView::Str(s) => seq![0u8] + encode_utf8(s),
        ValueView::Int(i) => seq![1u8] + spec_u64_to_le_bytes(i as u64).reverse(),
    }
}

pub proof fn lemma_value_bytes_injective(a: ValueView, b: ValueView)
    ensures value_bytes(a) == value_bytes(b) ==> a == b,
{
    broadcast use vstd::seq::group_seq_lemmas;
    if value_bytes(a) == value_bytes(b) {
        assert(value_bytes(a)[0] == value_bytes(b)[0]);
        match (a, b) {
            (ValueView::Str(s), ValueView::Str(t)) => {
                assert(encode_utf8(s) =~= value_bytes(a).drop_first());
                assert(encode_utf8(t) =~= value_bytes(b).drop_first());
                encode_utf8_decode_utf8(s);
                encode_utf8_decode_utf8(t);
            },
            (ValueView::Int(i), ValueView::Int(j)) => {
                lemma_auto_spec_u64_to_from_le_bytes();
                let left = spec_u64_to_le_bytes(i as u64);
                let right = spec_u64_to_le_bytes(j as u64);
                assert(left =~= right) by {
                    assert forall|k: int| 0 <= k < 8 implies left[k] == right[k] by {
                        assert(value_bytes(a)[8 - k] == value_bytes(b)[8 - k]);
                    }
                }
                assert(i as u64 == j as u64 ==> i == j) by (bit_vector);
            },
            _ => {},
        }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Value {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, rhs: &Self) -> bool { self@ == rhs@ }
}

pub closed spec fn hash_bytes(bytes: Seq<u8>) -> u64
    decreases bytes.len(),
{
    if bytes.len() == 0 { 0xcbf29ce484222325u64 }
    else { crate::key_hash::specs::spec_mix(hash_bytes(bytes.drop_last()), bytes.last() as u64) }
}

impl crate::key_hash::specs::KeyHashSpecImpl for Value {
    open spec fn obeys_hash_spec() -> bool { true }
    open spec fn hash_spec(&self) -> u64 {
        match self@ { ValueView::Str(s) => hash_bytes(encode_utf8(s)),
            ValueView::Int(i) => crate::key_hash::specs::spec_mix(1, i as u64) }
    }
}

impl vstd::std_specs::convert::FromSpecImpl<i64> for Value {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(i: i64) -> Self { Value::Int(i) }
}

} // verus!

#[verus_verify]
impl Value {
    /// Constructs a string value, moving the input if it is already owned.
    #[verus_spec(r => ensures r is Str, I::obeys_into_spec() ==> r == Self::Str(s.into_spec()))]
    pub fn str<I: Into<String>>(s: I) -> Self {
        Self::Str(s.into())
    }

    #[verus_spec(r => ensures r == Self::Int(i))]
    pub const fn int(i: i64) -> Self {
        Self::Int(i)
    }

    #[verus_spec(r => ensures r == value_ty(self@))]
    pub const fn ty(&self) -> Ty {
        match self {
            Self::Str(_) => Ty::Str,
            Self::Int(_) => Ty::Int,
        }
    }
}

verus! {

impl PartialEq for Value {
    fn eq(&self, rhs: &Self) -> bool {
        match (self, rhs) {
            (Value::Str(a), Value::Str(b)) => a.as_str() == b.as_str(),
            (Value::Int(a), Value::Int(b)) => *a == *b,
            _ => false,
        }
    }
}

impl crate::KeyHash for Value {
    fn key_hash(&self) -> u64 {
        match self {
            Value::Int(i) => crate::key_hash::mix(1, *i as u64),
            Value::Str(s) => {
                let bytes = s.as_str().as_bytes();
                let mut h = 0xcbf29ce484222325u64;
                let mut i = 0;
                assert(bytes@.take(0) =~= Seq::<u8>::empty());
                while i < bytes.len()
                    invariant i <= bytes.len(), h == hash_bytes(bytes@.take(i as int)),
                    decreases bytes.len() - i,
                {
                    h = crate::key_hash::mix(h, bytes[i] as u64);
                    assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
                    assert(bytes@.take(i + 1).last() == bytes@[i as int]);
                    i += 1;
                }
                assert(bytes@.take(i as int) =~= bytes@);
                h
            },
        }
    }
}

impl Value {
    /// Encodes this value for the store's byte interner.
    pub fn to_bytes(&self) -> (out: Vec<u8>)
        ensures out@ == value_bytes(self@),
    {
        broadcast use vstd::seq::group_seq_lemmas;
        match self {
            Self::Str(s) => {
                let bytes = s.as_str().as_bytes();
                let mut out = Vec::with_capacity(bytes.len().saturating_add(1));
                out.push(0);
                out.extend_from_slice(bytes);
                assert(out@ =~= value_bytes(self@));
                out
            },
            Self::Int(i) => {
                let x = *i as u64;
                let out = vec![1u8, ((x >> 56) & 255) as u8, ((x >> 48) & 255) as u8,
                    ((x >> 40) & 255) as u8, ((x >> 32) & 255) as u8, ((x >> 24) & 255) as u8,
                    ((x >> 16) & 255) as u8, ((x >> 8) & 255) as u8, (x & 255) as u8];
                proof {
                    spec_u64_to_le_bytes_to_open(x);
                    assert(out@ =~= value_bytes(self@));
                }
                out
            },
        }
    }
}

} // verus!

#[verus_verify]
impl From<&str> for Value {
    #[verus_spec(r => ensures r@ == ValueView::Str(s@))]
    fn from(s: &str) -> Self {
        Self::Str(s.to_owned())
    }
}

#[verus_verify]
impl From<i64> for Value {
    #[verus_spec(r => ensures r == Self::Int(i))]
    fn from(i: i64) -> Self {
        Self::Int(i)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

// Borrowed strings determine the result's characters, not the identity of its allocation.
impl<'a> vstd::std_specs::convert::FromSpecImpl<&'a str> for Value {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(s: &'a str) -> Self {
        Value::Str(choose|t: String| t@ == s@)
    }
}

} // verus!

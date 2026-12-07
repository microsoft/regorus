// Copyright (c) Microsoft Corporation. All rights reserved.
// Licensed under the MIT License.

use super::errors::HistoryError;
use alloc::vec::Vec;
use history_syntax::{KeyHash, MAX_ARITY, syntax::Component};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::verify::history_assumptions::*;
#[cfg(verus_keep_ghost)]
use crate::verify::history_specs::no_invariant_failure;
#[cfg(verus_keep_ghost)]
use verify::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;

pub type KernelResult<T> = core::result::Result<T, HistoryError>;
pub use crate::limits::MAX_GRAPH_BYTES;

// Keep a loop-body error in a local, stop the loop, and propagate it after the loop.
#[macro_export]
macro_rules! loop_try {
    ($expression:expr, $failure:ident) => {{
        let outcome = $expression;
        match outcome {
            Ok(value) => value,
            Err(error) => {
                $failure = Some(error);
                break;
            }
        }
    }};
}

// A checked iteration is one function call. No partially reborrowed store is
// carried by an early loop exit; success and failure meet at the loop condition.
#[macro_export]
macro_rules! scan {
    ($state:ident,$index:ident,$count:expr,$condition:expr,$value:ident=>$step:expr) => {{
        let mut $index = 0;
        while $index < $count && $condition {
            $state = match $state {
                Ok($value) => $step,
                Err(error) => Err(error),
            };
            $index = $index.saturating_add(1);
        }
    }};
    ($state:ident,$index:ident,$count:expr,$condition:expr,$value:ident=>$step:expr; $($spec:tt)*) => {{
        let mut $index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec($($spec)*))]
        while $index < $count && $condition {
            $state = match $state {
                Ok($value) => $step,
                Err(error) => Err(error),
            };
            $index = $index.saturating_add(1);
        }
    }};
}

macro_rules! id {
    ($name:ident) => {
        #[verus_verify]
        #[verus_verify(external_derive)]
        #[cfg_attr(verus_keep_ghost, derive(Structural))]
        #[derive(Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub(crate) u32);
        #[verus_verify]
        impl Clone for $name {
            #[verus_spec(result => ensures result == *self)]
            fn clone(&self) -> Self {
                *self
            }
        }
        #[verus_verify]
        impl KeyHash for $name {
            fn key_hash(&self) -> u64 {
                self.0 as u64
            }
        }
        #[verus_verify]
        impl $name {
            verus! {
                pub closed const ZERO: Self = Self(0);
            }

            #[verus_spec(result => ensures result as nat == self@)]
            pub const fn get(self) -> u32 {
                self.0
            }

            #[verus_spec(result => ensures
                                                self@ > usize::MAX || no_invariant_failure(result),
                                                self@ > usize::MAX || match result {
                                                    Ok(_) => true,
                                                    Err(error) => crate::spec::semantics::resource_error(error),
                                                },
                                                match result {
                                                    Ok(index) => index as nat == self@,
                                                    Err(error) => self@ > usize::MAX as nat && error is Invariant,
                                                },
                                            )]
            pub fn index(self) -> KernelResult<usize> {
                match usize::try_from(self.0) {
                    Ok(index) => Ok(index),
                    Err(_) => Err(HistoryError::graph_id_overflow()),
                }
            }
            #[verus_spec(result => ensures
                                                no_invariant_failure(result),
                                                match result {
                                                    Ok(_) => true,
                                                    Err(error) => crate::spec::semantics::resource_error(error),
                                                },
                                                match result {
                                                    Ok(id) => id@ == index as nat,
                                                    Err(error) => index as nat > u32::MAX as nat && error is GraphIndex,
                                                },
                                            )]
            pub fn from_index(index: usize) -> KernelResult<Self> {
                match u32::try_from(index) {
                    Ok(value) => Ok(Self(value)),
                    Err(_) => Err(HistoryError::graph_index_overflow()),
                }
            }
        }
    };
}
id!(TestId);
id!(RegexId);
id!(TransitionId);

// `eq` is proved equal to structural equality on the view, so derived `Hash` agrees with it.
#[allow(clippy::derived_hash_with_manual_eq)]
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, PartialOrd, Ord, Hash)]
pub enum Term {
    Constant(u64),
    Variable(Component),
    Absent,
}
#[allow(clippy::derived_hash_with_manual_eq)]
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, PartialOrd, Ord, Hash)]
pub enum Primitive {
    Eq { field: Component, term: Term },
}

#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug)]
pub struct Bindings {
    pub(crate) arity: u8,
    pub(crate) slots: [u64; MAX_ARITY],
}

#[cfg(verus_keep_ghost)]
verus! {
impl Bindings {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.arity <= MAX_ARITY
    }
}
}

#[verus_verify]
impl Bindings {
    #[verus_spec(result => requires values@.len() <= MAX_ARITY,
        ensures result@ == values@.map(|i: int, value: u64| value as nat))]
    pub fn new(values: &[u64]) -> Self {
        assert!(values.len() <= MAX_ARITY);
        let mut slots = [0; MAX_ARITY];
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant index <= values@.len() <= MAX_ARITY,
                forall|i: int| 0 <= i < MAX_ARITY ==> slots@[i] ==
                    if i < index { values@[i] } else { 0 },
            decreases values@.len() - index,
        ))]
        while index < values.len() {
            slots[index] = values[index];
            index += 1;
        }
        Self {
            arity: values.len() as u8,
            slots,
        }
    }

    #[verus_spec(result => requires index < self@.len(), ensures result as nat == self@[index as int])]
    pub fn get(&self, index: usize) -> u64 {
        proof! { use_type_invariant(self); }
        self.slots[index]
    }

    #[verus_spec(result => ensures result == self@.len(), result <= MAX_ARITY)]
    pub const fn arity(&self) -> usize {
        proof! { use_type_invariant(self); }
        self.arity as usize
    }
}

#[verus_verify]
impl PartialEq for Bindings {
    fn eq(&self, other: &Self) -> bool {
        proof! { use_type_invariant(self); use_type_invariant(other); }
        if self.arity != other.arity {
            return false;
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant index <= self.arity <= MAX_ARITY, self.arity == other.arity,
                forall|i: int| 0 <= i < index ==> self.slots@[i] == other.slots@[i],
            decreases self.arity - index,
        ))]
        while index < self.arity as usize {
            if self.slots[index] != other.slots[index] {
                proof! { assert(self@[index as int] != other@[index as int]); }
                return false;
            }
            index += 1;
        }
        proof! { assert(self@ =~= other@); }
        true
    }
}

impl Eq for Bindings {}

impl core::hash::Hash for Bindings {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(&self.slots[..self.arity as usize], state);
    }
}

#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, Hash)]
pub enum TestView<'a> {
    True,
    False,
    Atom {
        primitive: Primitive,
        positive: bool,
    },
    And(&'a [TestId]),
    Or(&'a [TestId]),
}
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, Hash)]
pub enum RegexKindView<'a> {
    Empty,
    All,
    Epsilon,
    Test(TestId),
    Union(&'a [RegexId]),
    Concat(&'a [RegexId]),
    Star(RegexId),
    Intersect(&'a [RegexId]),
    Not(RegexId),
}
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, Eq, Hash)]
pub struct RegexView<'a> {
    pub kind: RegexKindView<'a>,
    pub nullable: bool,
}
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug, Hash)]
pub enum TransitionView<'a> {
    Const(RegexId),
    If {
        test: TestId,
        then_transition: TransitionId,
        else_transition: TransitionId,
    },
    Union(&'a [TransitionId]),
    Intersect(&'a [TransitionId]),
    Not(TransitionId),
    Prepend {
        transition: TransitionId,
        prefix: &'a [RegexId],
    },
}

// Copy the drop-free operands before comparing. Deriving these enum comparisons
// delegates borrowed child fields to a reference-of-reference Eq implementation
// which the pinned extractor cannot interpret.
#[verus_verify]
#[verus_spec(result =>
    requires T::obeys_eq_spec(),
        forall|a: T, b: T| a.eq_spec(&b) == (a == b),
    ensures result == (left@ == right@),
)]
pub fn id_slice_eq<T: Copy + Eq>(left: &[T], right: &[T]) -> bool {
    let mut equal = left.len() == right.len();
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            T::obeys_eq_spec(),
            forall|a: T, b: T| a.eq_spec(&b) == (a == b),
            index <= left.len(),
            equal ==> left.len() == right.len(),
            equal ==> forall|i: int| 0 <= i < index ==> left@[i] == right@[i],
            !equal ==> left@ != right@,
        decreases left.len() - index,
    ))]
    while equal && index < left.len() {
        equal = match (left.get(index).copied(), right.get(index).copied()) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        };
        proof! {
            if equal {
                assert forall|i: int| 0 <= i <= index implies left@[i] == right@[i] by {}
            } else {
                assert(left@[index as int] != right@[index as int]);
                assert(left@ != right@);
            }
        }
        index = index.saturating_add(1);
    }
    proof! { if equal { assert(left@ =~= right@); } }
    equal
}
#[verus_verify]
impl PartialEq for Term {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Constant(a), Self::Constant(b)) => a == b,
            (Self::Variable(a), Self::Variable(b)) => a == b,
            (Self::Absent, Self::Absent) => true,
            _ => false,
        }
    }
}
impl Eq for Term {}
#[verus_verify]
impl PartialEq for Primitive {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Eq { field: p, term: t }, Self::Eq { field: q, term: u }) => p == q && t == u,
        }
    }
}
impl Eq for Primitive {}
#[verus_verify]
impl PartialEq for TestView<'_> {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::True, Self::True) | (Self::False, Self::False) => true,
            (
                Self::Atom {
                    primitive: p,
                    positive: x,
                },
                Self::Atom {
                    primitive: q,
                    positive: y,
                },
            ) => p == q && x == y,
            (Self::And(a), Self::And(b)) | (Self::Or(a), Self::Or(b)) => {
                proof! { lemma_test_ids_eq(a@, b@); }
                id_slice_eq(a, b)
            }
            _ => false,
        }
    }
}
impl Eq for TestView<'_> {}
#[verus_verify]
impl PartialEq for RegexKindView<'_> {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Empty, Self::Empty)
            | (Self::All, Self::All)
            | (Self::Epsilon, Self::Epsilon) => true,
            (Self::Test(a), Self::Test(b)) => a == b,
            (Self::Star(a), Self::Star(b)) | (Self::Not(a), Self::Not(b)) => a == b,
            (Self::Union(a), Self::Union(b))
            | (Self::Concat(a), Self::Concat(b))
            | (Self::Intersect(a), Self::Intersect(b)) => {
                proof! { lemma_regex_ids_eq(a@, b@); }
                id_slice_eq(a, b)
            }
            _ => false,
        }
    }
}
impl Eq for RegexKindView<'_> {}
#[verus_verify]
impl PartialEq for RegexView<'_> {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.nullable == other.nullable
    }
}
#[verus_verify]
impl PartialEq for TransitionView<'_> {
    #[verus_spec(result => ensures result == (self@ == other@))]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Const(a), Self::Const(b)) => a == b,
            (
                Self::If {
                    test: a,
                    then_transition: b,
                    else_transition: c,
                },
                Self::If {
                    test: x,
                    then_transition: y,
                    else_transition: z,
                },
            ) => a == x && b == y && c == z,
            (Self::Union(a), Self::Union(b)) | (Self::Intersect(a), Self::Intersect(b)) => {
                proof! { lemma_transition_ids_eq(a@, b@); }
                id_slice_eq(a, b)
            }
            (Self::Not(a), Self::Not(b)) => a == b,
            (
                Self::Prepend {
                    transition: a,
                    prefix: x,
                },
                Self::Prepend {
                    transition: b,
                    prefix: y,
                },
            ) => {
                proof! { lemma_regex_ids_eq(x@, y@); }
                a == b && id_slice_eq(x, y)
            }
            _ => false,
        }
    }
}
impl Eq for TransitionView<'_> {}

#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy, Debug)]
pub struct Constants {
    pub test_true: TestId,
    pub test_false: TestId,
    pub empty: RegexId,
    pub all: RegexId,
    pub epsilon: RegexId,
    pub transition_empty: TransitionId,
    pub transition_all: TransitionId,
    pub transition_epsilon: TransitionId,
}
/// Store-backed graph operations. In verified code, error exclusions are opt-in
/// through `KernelStoreSpec`; custom stores retain arbitrary errors by default.
#[cfg(not(verus_keep_ghost))]
pub trait KernelStore {
    fn checkpoint(&mut self) -> KernelResult<()>;
    fn charge_constructor(&mut self) -> KernelResult<()>;
    fn charge_aux(&mut self, bytes: usize) -> KernelResult<()>;
    fn reserve_derivatives(
        &mut self,
        values: &mut Vec<Option<TransitionId>>,
        additional: usize,
    ) -> KernelResult<()>;
    fn reserve_atoms(&mut self, values: &mut Vec<TestId>, additional: usize) -> KernelResult<()>;
    fn constants(&self) -> Constants;
    fn test(&self, id: TestId) -> KernelResult<TestView<'_>>;
    fn regex(&self, id: RegexId) -> KernelResult<RegexView<'_>>;
    fn transition(&self, id: TransitionId) -> KernelResult<TransitionView<'_>>;
    fn intern_test(&mut self, node: TestView<'_>) -> KernelResult<TestId>;
    fn intern_regex(&mut self, kind: RegexKindView<'_>, nullable: bool) -> KernelResult<RegexId>;
    fn intern_transition(&mut self, node: TransitionView<'_>) -> KernelResult<TransitionId>;
}

#[cfg(verus_keep_ghost)]
verus! {
pub trait KernelStore: KernelStoreSpec {
    fn checkpoint(&mut self) -> (r: KernelResult<()>)
        ensures final(self).graph() == old(self).graph(),
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() && old(self).valid_store() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() && old(self).valid_store() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() && old(self).valid_store() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).valid_store() == old(self).valid_store(), final(self).restoration() == old(self).restoration();
    fn charge_constructor(&mut self) -> (r: KernelResult<()>)
        ensures final(self).graph() == old(self).graph(),
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() && old(self).valid_store() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() && old(self).valid_store() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() && old(self).valid_store() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).valid_store() == old(self).valid_store(), final(self).restoration() == old(self).restoration();
    fn charge_aux(&mut self, bytes: usize) -> (r: KernelResult<()>)
        ensures final(self).graph() == old(self).graph(),
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() && old(self).valid_store() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() && old(self).valid_store() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() && old(self).valid_store() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            old(self).valid_store() ==> final(self).valid_store(), final(self).restoration() == old(self).restoration();
    fn reserve_derivatives(&mut self, values: &mut Vec<Option<TransitionId>>, additional: usize)
        -> (r: KernelResult<()>)
        ensures final(self).graph() == old(self).graph(), final(values)@ == old(values)@,
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() && old(self).valid_store() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() && old(self).valid_store() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() && old(self).valid_store() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).valid_store() == old(self).valid_store(), final(self).restoration() == old(self).restoration();
    fn reserve_atoms(&mut self, values: &mut Vec<TestId>, additional: usize)
        -> (r: KernelResult<()>)
        ensures final(self).graph() == old(self).graph(), final(values)@ == old(values)@,
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() && old(self).valid_store() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() && old(self).valid_store() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() && old(self).valid_store() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).valid_store() == old(self).valid_store(), final(self).restoration() == old(self).restoration();
    fn constants(&self) -> (r: Constants)
        ensures r@ == self.graph().constants;
    // Valid production lookups allocate nothing and always find their live node.
    // Totality is needed by AtomSet validation, which deliberately masks lookup errors.
    fn test(&self, id: TestId) -> (r: KernelResult<TestView<'_>>)
        ensures r matches Ok(v) ==> id@ < self.graph().tests.len()
            && v@ == self.graph().tests[id@ as int],
            self.errors_are_resource() && self.valid_store() && id@ < self.graph().tests.len() ==>
                r is Ok && (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            self.errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            self.errors_are_non_invariant() && self.valid_store() && id@ < self.graph().tests.len()
                ==> r is Ok && no_invariant_failure(r),
            self.errors_are_non_invalid_policy() && self.valid_store() && id@ < self.graph().tests.len()
                ==> !(r matches Err(HistoryError::InvalidPolicy { .. }));
    fn regex(&self, id: RegexId) -> (r: KernelResult<RegexView<'_>>)
        ensures r matches Ok(v) ==> id@ < self.graph().regexes.len()
            && v@ == self.graph().regexes[id@ as int],
            self.errors_are_resource() && self.valid_store() && id@ < self.graph().regexes.len() ==>
                r is Ok && (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            self.errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            self.errors_are_non_invariant() && self.valid_store() && id@ < self.graph().regexes.len()
                ==> r is Ok && no_invariant_failure(r),
            self.errors_are_non_invalid_policy() && self.valid_store() && id@ < self.graph().regexes.len()
                ==> !(r matches Err(HistoryError::InvalidPolicy { .. }));
    fn transition(&self, id: TransitionId) -> (r: KernelResult<TransitionView<'_>>)
        ensures r matches Ok(v) ==> id@ < self.graph().transitions.len()
            && v@ == self.graph().transitions[id@ as int],
            self.errors_are_resource() && self.valid_store() && id@ < self.graph().transitions.len() ==>
                r is Ok && (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            self.errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            self.errors_are_non_invariant() && self.valid_store() && id@ < self.graph().transitions.len()
                ==> r is Ok && no_invariant_failure(r),
            self.errors_are_non_invalid_policy() && self.valid_store() && id@ < self.graph().transitions.len()
                ==> !(r matches Err(HistoryError::InvalidPolicy { .. }));
    fn intern_test(&mut self, node: TestView<'_>) -> (r: KernelResult<TestId>)
        requires old(self).valid_store(), test_node_wf(old(self).graph(), node@),
        ensures
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).restoration() == old(self).restoration(),
            final(self).valid_store(),
            graph_extends(old(self).graph(), final(self).graph()),
            tables_wf(old(self).graph()) ==> tables_wf(final(self).graph()),
            graph_wf(old(self).graph()) ==> graph_wf(final(self).graph()),
            r matches Ok(id) ==> id@ < final(self).graph().tests.len()
                && final(self).graph().tests[id@ as int] == node@;
    fn intern_regex(&mut self, kind: RegexKindView<'_>, nullable: bool)
        -> (r: KernelResult<RegexId>)
        requires old(self).valid_store(), regex_node_wf(old(self).graph(), RegexNode { kind: kind@, nullable }),
        ensures
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).restoration() == old(self).restoration(),
            final(self).valid_store(),
            graph_extends(old(self).graph(), final(self).graph()),
            tables_wf(old(self).graph()) ==> tables_wf(final(self).graph()),
            graph_wf(old(self).graph()) ==> graph_wf(final(self).graph()),
            r matches Ok(id) ==> id@ < final(self).graph().regexes.len()
                && final(self).graph().regexes[id@ as int] == (RegexNode { kind: kind@, nullable });
    fn intern_transition(&mut self, node: TransitionView<'_>) -> (r: KernelResult<TransitionId>)
        requires old(self).valid_store(), transition_node_wf(old(self).graph(), node@),
        ensures
            final(self).errors_are_non_owner() == old(self).errors_are_non_owner(),
            final(self).errors_are_non_invariant() == old(self).errors_are_non_invariant(),
            final(self).errors_are_non_invalid_policy() == old(self).errors_are_non_invalid_policy(),
            final(self).errors_are_resource() == old(self).errors_are_resource(),
            old(self).errors_are_resource() ==>
                (r matches Err(error) ==> crate::spec::semantics::resource_error(error)),
            old(self).errors_are_non_owner() ==> r != Err(HistoryError::WrongHistoryOwner),
            old(self).errors_are_non_invariant() ==> no_invariant_failure(r),
            old(self).errors_are_non_invalid_policy() ==> !(r matches Err(HistoryError::InvalidPolicy { .. })),
            final(self).restoration() == old(self).restoration(),
            final(self).valid_store(),
            graph_extends(old(self).graph(), final(self).graph()),
            tables_wf(old(self).graph()) ==> tables_wf(final(self).graph()),
            graph_wf(old(self).graph()) ==> graph_wf(final(self).graph()),
            r matches Ok(id) ==> id@ < final(self).graph().transitions.len()
                && final(self).graph().transitions[id@ as int] == node@;
}
}

#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Debug)]
pub struct AtomSet {
    ids: Vec<TestId>,
}
#[verus_verify]
impl AtomSet {
    #[verus_spec(result => ensures result@ == self@)]
    pub const fn ids(&self) -> &[TestId] {
        self.ids.as_slice()
    }
    #[allow(
        clippy::option_if_let_else,
        reason = "Explicit matches preserve the Verus proof structure"
    )]
    #[verus_verify]
    #[verus_spec(result => ensures
        final(store).graph() == old(store).graph(),
        final(store).valid_store() == old(store).valid_store(),
        final(store).restoration() == old(store).restoration(),
        final(store).errors_are_non_owner() == old(store).errors_are_non_owner(),
        final(store).errors_are_non_invariant() == old(store).errors_are_non_invariant(),
        final(store).errors_are_non_invalid_policy() == old(store).errors_are_non_invalid_policy(),
        final(store).errors_are_resource() == old(store).errors_are_resource(),
        old(store).errors_are_resource() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@) && index < ids@.len()
            && previous == (if index == 0 { None } else { Some(ids@[index as int - 1]) })
            ==> (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        old(store).errors_are_non_invariant() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@) && index < ids@.len()
            && previous == (if index == 0 { None } else { Some(ids@[index as int - 1]) })
            ==> no_invariant_failure(result),
        old(store).errors_are_non_invalid_policy() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@) && index < ids@.len()
            && previous == (if index == 0 { None } else { Some(ids@[index as int - 1]) })
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        old(store).errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        match result {
            Ok(Some(id)) => index < ids@.len() && id == ids@[index as int]
                && id@ < final(store).graph().tests.len()
                && (final(store).graph().tests[id@ as int] matches TestNode::Atom(_, true))
                && match previous { Some(prev) => prev@ < id@, None => true },
            _ => result is Err,
        },
    )]
    fn validate_id<G: KernelStore>(
        store: &mut G,
        ids: &[TestId],
        index: usize,
        previous: Option<TestId>,
    ) -> KernelResult<Option<TestId>> {
        store.checkpoint()?;
        let id = match ids.get(index) {
            Some(v) => *v,
            None => return Err(HistoryError::invalid_atom_set()),
        };
        proof! {
            if (store.errors_are_non_invariant() || store.errors_are_resource()) && store.valid_store()
                && atom_ids_wf(store.graph(), ids@) && index < ids@.len()
                && previous == (if index == 0 { None } else { Some(ids@[index as int - 1]) }) {
                assert(id@ < store.graph().tests.len());
                assert(store.graph().tests[id@ as int] matches TestNode::Atom(_, true));
                if index > 0 {
                    assert(test_ids(ids@)[index as int - 1] < test_ids(ids@)[index as int]);
                }
            }
        }
        let valid = matches!(id.head(store), Ok(TestHead::Atom(_, true)));
        let unordered = match previous {
            Some(prev) => prev >= id,
            None => false,
        };
        if !valid || unordered {
            Err(HistoryError::invalid_atom_set())
        } else {
            Ok(Some(id))
        }
    }
    #[verus_verify]
    #[verus_spec(result => ensures
        final(store).graph() == old(store).graph(),
        final(store).valid_store() == old(store).valid_store(),
        final(store).restoration() == old(store).restoration(),
        final(store).errors_are_non_owner() == old(store).errors_are_non_owner(),
        final(store).errors_are_non_invariant() == old(store).errors_are_non_invariant(),
        final(store).errors_are_non_invalid_policy() == old(store).errors_are_non_invalid_policy(),
        final(store).errors_are_resource() == old(store).errors_are_resource(),
        old(store).errors_are_resource() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@)
            ==> (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        old(store).errors_are_non_invariant() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@) ==> no_invariant_failure(result),
        old(store).errors_are_non_invalid_policy() && old(store).valid_store()
            && atom_ids_wf(old(store).graph(), ids@) ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        old(store).errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        match result { Ok(atoms) => atoms@ == ids@ && atom_ids_wf(final(store).graph(), atoms@), Err(_) => true },
    )]
    pub fn new<G: KernelStore>(store: &mut G, ids: Vec<TestId>) -> KernelResult<Self> {
        let mut state = Ok(None);
        scan!(state,index,ids.len(),state.is_ok(),previous=>Self::validate_id(store,&ids,index,previous);
            invariant
                store.graph() == old(store).graph(),
                store.valid_store() == old(store).valid_store(),
                store.restoration() == old(store).restoration(),
                store.errors_are_non_owner() == old(store).errors_are_non_owner(),
                store.errors_are_non_invariant() == old(store).errors_are_non_invariant(),
                store.errors_are_non_invalid_policy() == old(store).errors_are_non_invalid_policy(),
                store.errors_are_resource() == old(store).errors_are_resource(),
                old(store).errors_are_resource() && old(store).valid_store()
                    && atom_ids_wf(old(store).graph(), ids@)
                    ==> (state matches Err(error) ==> crate::spec::semantics::resource_error(error)),
                old(store).errors_are_non_invariant() && old(store).valid_store()
                    && atom_ids_wf(old(store).graph(), ids@) ==> no_invariant_failure(state),
                old(store).errors_are_non_invalid_policy() && old(store).valid_store()
                    && atom_ids_wf(old(store).graph(), ids@) ==> !(state matches Err(HistoryError::InvalidPolicy { .. })),
                old(store).errors_are_non_owner() ==> state != Err(HistoryError::WrongHistoryOwner),
                index <= ids.len(),
                match state {
                    Ok(previous) => atom_prefix_wf(store.graph(), ids@, index as nat)
                        && previous == if index == 0 { None } else { Some(ids@[index as int - 1]) },
                    Err(_) => true,
                },
            decreases ids.len() - index,
        );
        state?;
        Ok(AtomSet { ids })
    }
}

// Drop-free heads end store-backed slice borrows before any mutable operation.
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy)]
pub enum TestHead {
    True,
    False,
    Atom(Primitive, bool),
    And(usize),
    Or(usize),
}
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy)]
pub enum RegexHead {
    Empty,
    All,
    Epsilon,
    Test(TestId),
    Union(usize),
    Concat(usize),
    Star(RegexId),
    Intersect(usize),
    Not(RegexId),
}
#[verus_verify]
#[verus_verify(external_derive)]
#[derive(Clone, Copy)]
pub enum TransitionHead {
    Const(RegexId),
    If(TestId, TransitionId, TransitionId),
    Union(usize),
    Intersect(usize),
    Not(TransitionId),
    Prepend(TransitionId, usize),
}
impl TestId {
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().tests.len()
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().tests.len()
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().tests.len()
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(head) => self@ < store.graph().tests.len() && head@ == test_node_head(store.graph().tests[self@ as int]),
        Err(_) => true,
    })]
    pub fn head<G: KernelStore>(self, store: &G) -> KernelResult<TestHead> {
        Ok(match store.test(self)? {
            TestView::True => TestHead::True,
            TestView::False => TestHead::False,
            TestView::Atom {
                primitive,
                positive,
            } => TestHead::Atom(primitive, positive),
            TestView::And(xs) => TestHead::And(xs.len()),
            TestView::Or(xs) => TestHead::Or(xs.len()),
        })
    }
}

impl RegexId {
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().regexes.len()
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().regexes.len()
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().regexes.len()
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(head) => self@ < store.graph().regexes.len() && head@ == regex_node_head(store.graph().regexes[self@ as int].kind),
        Err(_) => true,
    })]
    pub fn head<G: KernelStore>(self, store: &G) -> KernelResult<RegexHead> {
        Ok(match store.regex(self)?.kind {
            RegexKindView::Empty => RegexHead::Empty,
            RegexKindView::All => RegexHead::All,
            RegexKindView::Epsilon => RegexHead::Epsilon,
            RegexKindView::Test(t) => RegexHead::Test(t),
            RegexKindView::Union(xs) => RegexHead::Union(xs.len()),
            RegexKindView::Concat(xs) => RegexHead::Concat(xs.len()),
            RegexKindView::Star(inner) => RegexHead::Star(inner),
            RegexKindView::Intersect(xs) => RegexHead::Intersect(xs.len()),
            RegexKindView::Not(inner) => RegexHead::Not(inner),
        })
    }
}

impl TransitionId {
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().transitions.len()
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().transitions.len()
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().transitions.len()
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(head) => self@ < store.graph().transitions.len() && head@ == transition_node_head(store.graph().transitions[self@ as int]),
        Err(_) => true,
    })]
    pub fn head<G: KernelStore>(self, store: &G) -> KernelResult<TransitionHead> {
        Ok(match store.transition(self)? {
            TransitionView::Const(r) => TransitionHead::Const(r),
            TransitionView::If {
                test,
                then_transition,
                else_transition,
            } => TransitionHead::If(test, then_transition, else_transition),
            TransitionView::Union(xs) => TransitionHead::Union(xs.len()),
            TransitionView::Intersect(xs) => TransitionHead::Intersect(xs.len()),
            TransitionView::Not(inner) => TransitionHead::Not(inner),
            TransitionView::Prepend { transition, prefix } => {
                TransitionHead::Prepend(transition, prefix.len())
            }
        })
    }
}

impl TestId {
    #[allow(
        clippy::option_if_let_else,
        reason = "Explicit matches preserve the Verus proof structure"
    )]
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().tests.len()
            && test_node_child(store.graph().tests[self@ as int], index as nat) is Some
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().tests.len()
            && test_node_child(store.graph().tests[self@ as int], index as nat) is Some
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().tests.len()
            && test_node_child(store.graph().tests[self@ as int], index as nat) is Some
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(child) => self@ < store.graph().tests.len() && test_node_child(store.graph().tests[self@ as int], index as nat) == Some(child@),
        Err(_) => true,
    })]
    pub fn child<G: KernelStore>(self, store: &G, index: usize) -> KernelResult<Self> {
        match store.test(self)? {
            TestView::And(xs) | TestView::Or(xs) => match xs.get(index) {
                Some(value) => Ok(*value),
                None => Err(HistoryError::normalization_invariant()),
            },
            _ => Err(HistoryError::normalization_invariant()),
        }
    }
}

impl RegexId {
    #[allow(
        clippy::option_if_let_else,
        reason = "Explicit matches preserve the Verus proof structure"
    )]
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().regexes.len()
            && regex_node_child(store.graph().regexes[self@ as int].kind, index as nat) is Some
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().regexes.len()
            && regex_node_child(store.graph().regexes[self@ as int].kind, index as nat) is Some
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().regexes.len()
            && regex_node_child(store.graph().regexes[self@ as int].kind, index as nat) is Some
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(child) => self@ < store.graph().regexes.len() && regex_node_child(store.graph().regexes[self@ as int].kind, index as nat) == Some(child@),
        Err(_) => true,
    })]
    pub fn child<G: KernelStore>(self, store: &G, index: usize) -> KernelResult<Self> {
        match store.regex(self)?.kind {
            RegexKindView::Union(xs) | RegexKindView::Concat(xs) | RegexKindView::Intersect(xs) => {
                match xs.get(index) {
                    Some(value) => Ok(*value),
                    None => Err(HistoryError::normalization_invariant()),
                }
            }
            _ => Err(HistoryError::normalization_invariant()),
        }
    }
}

impl TransitionId {
    #[allow(
        clippy::option_if_let_else,
        reason = "Explicit matches preserve the Verus proof structure"
    )]
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_child(store.graph().transitions[self@ as int], index as nat) is Some
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_child(store.graph().transitions[self@ as int], index as nat) is Some
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_child(store.graph().transitions[self@ as int], index as nat) is Some
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(child) => self@ < store.graph().transitions.len() && transition_node_child(store.graph().transitions[self@ as int], index as nat) == Some(child@),
        Err(_) => true,
    })]
    pub fn child<G: KernelStore>(self, store: &G, index: usize) -> KernelResult<Self> {
        match store.transition(self)? {
            TransitionView::Union(xs) | TransitionView::Intersect(xs) => match xs.get(index) {
                Some(value) => Ok(*value),
                None => Err(HistoryError::normalization_invariant()),
            },
            _ => Err(HistoryError::normalization_invariant()),
        }
    }
}

impl TransitionId {
    #[allow(
        clippy::option_if_let_else,
        reason = "Explicit matches preserve the Verus proof structure"
    )]
    #[verus_verify]
    #[verus_spec(result => ensures
        store.errors_are_non_owner() ==> result != Err(HistoryError::WrongHistoryOwner),
        store.errors_are_non_invariant() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_prefix(store.graph().transitions[self@ as int], index as nat) is Some
            ==> result is Ok && no_invariant_failure(result),
        store.errors_are_non_invalid_policy() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_prefix(store.graph().transitions[self@ as int], index as nat) is Some
            ==> !(result matches Err(HistoryError::InvalidPolicy { .. })),
        store.errors_are_resource() && store.valid_store() && self@ < store.graph().transitions.len()
            && transition_node_prefix(store.graph().transitions[self@ as int], index as nat) is Some
            ==> result is Ok && (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
        match result {
        Ok(child) => self@ < store.graph().transitions.len() && transition_node_prefix(store.graph().transitions[self@ as int], index as nat) == Some(child@),
        Err(_) => true,
    })]
    pub fn prefix_child<G: KernelStore>(self, store: &G, index: usize) -> KernelResult<RegexId> {
        match store.transition(self)? {
            TransitionView::Prepend { prefix, .. } => match prefix.get(index) {
                Some(value) => Ok(*value),
                None => Err(HistoryError::normalization_invariant()),
            },
            _ => Err(HistoryError::normalization_invariant()),
        }
    }
}

#[cfg(verus_keep_ghost)]
pub mod verify {
    use super::*;
    use crate::verify::history_specs::{self as language, Regex, Transition};
    use crate::verify::history_specs::{EventView, Subst};
    use alloc::boxed::Box;
    use vstd::std_specs::cmp::{OrdSpecImpl, PartialEqSpecImpl, PartialOrdSpecImpl};

    macro_rules! id_model {
        ($id:ident, $ids:ident, $lemma:ident) => { verus! {
            impl View for $id {
                type V = nat;
                open(crate) spec fn view(&self) -> nat { self.0 as nat }
            }
            impl PartialEqSpecImpl for $id {
                open spec fn obeys_eq_spec() -> bool { true }
                open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
            }
            impl history_syntax::key_hash::specs::KeyHashSpecImpl for $id {
                open spec fn obeys_hash_spec() -> bool { true }
                open spec fn hash_spec(&self) -> u64 { self@ as u64 }
            }
            impl OrdSpecImpl for $id {
                open spec fn obeys_cmp_spec() -> bool { true }
                open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
                    if self@ < other@ { core::cmp::Ordering::Less }
                    else if self@ == other@ { core::cmp::Ordering::Equal }
                    else { core::cmp::Ordering::Greater }
                }
            }
            impl PartialOrdSpecImpl for $id {
                open spec fn obeys_partial_cmp_spec() -> bool { true }
                open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
                    Some(if self@ < other@ { core::cmp::Ordering::Less }
                        else if self@ == other@ { core::cmp::Ordering::Equal }
                        else { core::cmp::Ordering::Greater })
                }
            }
            impl $id {
                /// Proof-only ID with an exact view; the payload itself stays crate-private.
                pub closed spec fn from_view(value: u32) -> Self { Self(value) }
                pub broadcast proof fn lemma_from_view(value: u32)
                    ensures #[trigger] Self::from_view(value)@ == value as nat,
                {}
                /// The payload bound and injectivity that crate-local proofs read off `self.0`.
                pub broadcast proof fn lemma_view(id: Self)
                    ensures (#[trigger] id@) <= u32::MAX, id == Self::from_view(id@ as u32),
                {}
                /// Equality and order are those of the view on `nat`: vstd's total-order laws,
                /// which `sort_unstable`, `binary_search` and `dedup` require of their elements.
                pub proof fn lemma_obeys_cmp()
                    ensures vstd::laws_cmp::obeys_cmp::<Self>(),
                {
                    reveal(vstd::laws_eq::obeys_eq_spec_properties);
                    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
                    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
                    reveal(vstd::laws_cmp::obeys_cmp_ord);
                }
                /// `eq_spec` compares the view and `hash_spec` is a function of the payload, so an
                /// ID is a hash key (`key_laws`).
                pub proof fn lemma_key_laws()
                    ensures crate::spec::hypotheses::key_laws::<Self>(),
                {
                }
            }
            pub open spec fn $ids(ids: Seq<$id>) -> Seq<nat> {
                Seq::new(ids.len(), |i: int| ids[i]@)
            }
            pub proof fn $lemma(a: Seq<$id>, b: Seq<$id>)
                ensures ($ids(a) == $ids(b)) == (a == b),
            {
                if $ids(a) == $ids(b) {
                    assert($ids(a).len() == a.len());
                    assert($ids(b).len() == b.len());
                    assert(a.len() == b.len());
                    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                        assert($ids(a)[i] == a[i]@);
                        assert($ids(b)[i] == b[i]@);
                    }
                    assert(a =~= b);
                }
            }
        }};
    }
    id_model!(TestId, test_ids, lemma_test_ids_eq);
    id_model!(RegexId, regex_ids, lemma_regex_ids_eq);
    id_model!(TransitionId, transition_ids, lemma_transition_ids_eq);

    verus! {

    pub enum GTerm { Constant(nat), Variable(Component), Absent }
    pub enum Primitive { Eq(Component, GTerm) }
    pub enum TestNode { True, False, Atom(Primitive, bool), And(Seq<nat>), Or(Seq<nat>) }
    pub enum Test { True, False, Atom(Primitive, bool), And(Seq<Test>), Or(Seq<Test>) }
    pub enum RegexKindNode {
        Empty, All, Epsilon, Test(nat), Union(Seq<nat>), Concat(Seq<nat>),
        Star(nat), Intersect(Seq<nat>), Not(nat),
    }
    pub struct RegexNode { pub kind: RegexKindNode, pub nullable: bool }
    pub enum TransitionNode {
        Const(nat), If(nat, nat, nat), Union(Seq<nat>), Intersect(Seq<nat>),
        Not(nat), Prepend(nat, Seq<nat>),
    }
    pub struct ConstantsModel {
        pub test_true: nat, pub test_false: nat,
        pub empty: nat, pub all: nat, pub epsilon: nat,
        pub transition_empty: nat, pub transition_all: nat, pub transition_epsilon: nat,
    }
    pub struct Graph {
        pub tests: Seq<TestNode>, pub regexes: Seq<RegexNode>,
        pub transitions: Seq<TransitionNode>, pub constants: ConstantsModel,
    }
    pub enum TestHeadNode { True, False, Atom(Primitive, bool), And(nat), Or(nat) }
    pub enum RegexHeadNode {
        Empty, All, Epsilon, Test(nat), Union(nat), Concat(nat), Star(nat), Intersect(nat), Not(nat),
    }
    pub enum TransitionHeadNode { Const(nat), If(nat, nat, nat), Union(nat), Intersect(nat), Not(nat), Prepend(nat, nat) }

    impl PartialEqSpecImpl for super::Term {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    impl PartialEqSpecImpl for super::Primitive {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    impl PartialEqSpecImpl for TestView<'_> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    impl PartialEqSpecImpl for RegexKindView<'_> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    impl PartialEqSpecImpl for RegexView<'_> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    impl PartialEqSpecImpl for TransitionView<'_> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }

    impl View for super::Term {
        type V = GTerm;
        open spec fn view(&self) -> GTerm {
            match self {
                super::Term::Constant(c) => GTerm::Constant(*c as nat),
                super::Term::Variable(v) => GTerm::Variable(*v),
                super::Term::Absent => GTerm::Absent,
            }
        }
    }
    impl View for super::Primitive {
        type V = Primitive;
        open spec fn view(&self) -> Primitive {
            match self { super::Primitive::Eq { field, term } => Primitive::Eq(*field, term@) }
        }
    }
    impl View for Bindings {
        type V = Subst;
        open(crate) spec fn view(&self) -> Subst {
            Seq::new(self.arity as nat, |i: int| self.slots@[i] as nat)
        }
    }
    impl PartialEqSpecImpl for Bindings {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
    }
    /// Binding coordinates fit u64, including zero-valued unbound slots.
    pub broadcast proof fn lemma_bindings_view_wf(bindings: Bindings)
        ensures language::event_wf(#[trigger] bindings@, bindings@.len()),
    {}

    /// Representation facts restored for proofs outside this crate, where the payload views are opaque.
    pub broadcast group group_kernel_views {
        TestId::lemma_from_view, TestId::lemma_view,
        RegexId::lemma_from_view, RegexId::lemma_view,
        TransitionId::lemma_from_view, TransitionId::lemma_view,
        lemma_bindings_view_wf,
    }

    impl View for TestView<'_> {
        type V = TestNode;
        open spec fn view(&self) -> TestNode {
            match self {
                TestView::True => TestNode::True, TestView::False => TestNode::False,
                TestView::Atom { primitive, positive } => TestNode::Atom(primitive@, *positive),
                TestView::And(ids) => TestNode::And(test_ids(ids@)), TestView::Or(ids) => TestNode::Or(test_ids(ids@)),
            }
        }
    }
    impl View for RegexKindView<'_> {
        type V = RegexKindNode;
        open spec fn view(&self) -> RegexKindNode {
            match self {
                RegexKindView::Empty => RegexKindNode::Empty, RegexKindView::All => RegexKindNode::All,
                RegexKindView::Epsilon => RegexKindNode::Epsilon, RegexKindView::Test(t) => RegexKindNode::Test(t@),
                RegexKindView::Union(ids) => RegexKindNode::Union(regex_ids(ids@)),
                RegexKindView::Concat(ids) => RegexKindNode::Concat(regex_ids(ids@)),
                RegexKindView::Star(r) => RegexKindNode::Star(r@),
                RegexKindView::Intersect(ids) => RegexKindNode::Intersect(regex_ids(ids@)),
                RegexKindView::Not(r) => RegexKindNode::Not(r@),
            }
        }
    }
    impl View for RegexView<'_> {
        type V = RegexNode;
        open spec fn view(&self) -> RegexNode { RegexNode { kind: self.kind@, nullable: self.nullable } }
    }
    impl View for TransitionView<'_> {
        type V = TransitionNode;
        open spec fn view(&self) -> TransitionNode {
            match self {
                TransitionView::Const(r) => TransitionNode::Const(r@),
                TransitionView::If { test, then_transition, else_transition } => TransitionNode::If(test@, then_transition@, else_transition@),
                TransitionView::Union(ids) => TransitionNode::Union(transition_ids(ids@)),
                TransitionView::Intersect(ids) => TransitionNode::Intersect(transition_ids(ids@)),
                TransitionView::Not(t) => TransitionNode::Not(t@),
                TransitionView::Prepend { transition, prefix } => TransitionNode::Prepend(transition@, regex_ids(prefix@)),
            }
        }
    }
    impl View for Constants {
        type V = ConstantsModel;
        open spec fn view(&self) -> ConstantsModel {
            ConstantsModel { test_true: self.test_true@, test_false: self.test_false@,
                empty: self.empty@, all: self.all@, epsilon: self.epsilon@,
                transition_empty: self.transition_empty@, transition_all: self.transition_all@,
                transition_epsilon: self.transition_epsilon@ }
        }
    }
    impl View for AtomSet {
        type V = Seq<TestId>;
        open(super) spec fn view(&self) -> Seq<TestId> { self.ids@ }
    }
    impl View for TestHead {
        type V = TestHeadNode;
        open spec fn view(&self) -> TestHeadNode {
            match self {
                TestHead::True => TestHeadNode::True, TestHead::False => TestHeadNode::False,
                TestHead::Atom(p, b) => TestHeadNode::Atom(p@, *b),
                TestHead::And(n) => TestHeadNode::And(*n as nat), TestHead::Or(n) => TestHeadNode::Or(*n as nat),
            }
        }
    }
    impl View for RegexHead {
        type V = RegexHeadNode;
        open spec fn view(&self) -> RegexHeadNode {
            match self {
                RegexHead::Empty => RegexHeadNode::Empty, RegexHead::All => RegexHeadNode::All,
                RegexHead::Epsilon => RegexHeadNode::Epsilon, RegexHead::Test(t) => RegexHeadNode::Test(t@),
                RegexHead::Union(n) => RegexHeadNode::Union(*n as nat), RegexHead::Concat(n) => RegexHeadNode::Concat(*n as nat),
                RegexHead::Star(r) => RegexHeadNode::Star(r@), RegexHead::Intersect(n) => RegexHeadNode::Intersect(*n as nat),
                RegexHead::Not(r) => RegexHeadNode::Not(r@),
            }
        }
    }
    impl View for TransitionHead {
        type V = TransitionHeadNode;
        open spec fn view(&self) -> TransitionHeadNode {
            match self {
                TransitionHead::Const(r) => TransitionHeadNode::Const(r@),
                TransitionHead::If(t, a, b) => TransitionHeadNode::If(t@, a@, b@),
                TransitionHead::Union(n) => TransitionHeadNode::Union(*n as nat),
                TransitionHead::Intersect(n) => TransitionHeadNode::Intersect(*n as nat),
                TransitionHead::Not(t) => TransitionHeadNode::Not(t@),
                TransitionHead::Prepend(t, n) => TransitionHeadNode::Prepend(t@, *n as nat),
            }
        }
    }

    pub open spec fn test_node_head(node: TestNode) -> TestHeadNode {
        match node {
            TestNode::True => TestHeadNode::True, TestNode::False => TestHeadNode::False,
            TestNode::Atom(p, b) => TestHeadNode::Atom(p, b), TestNode::And(cs) => TestHeadNode::And(cs.len()), TestNode::Or(cs) => TestHeadNode::Or(cs.len()),
        }
    }
    pub open spec fn regex_node_head(node: RegexKindNode) -> RegexHeadNode {
        match node {
            RegexKindNode::Empty => RegexHeadNode::Empty, RegexKindNode::All => RegexHeadNode::All,
            RegexKindNode::Epsilon => RegexHeadNode::Epsilon, RegexKindNode::Test(t) => RegexHeadNode::Test(t),
            RegexKindNode::Union(cs) => RegexHeadNode::Union(cs.len()), RegexKindNode::Concat(cs) => RegexHeadNode::Concat(cs.len()),
            RegexKindNode::Star(r) => RegexHeadNode::Star(r), RegexKindNode::Intersect(cs) => RegexHeadNode::Intersect(cs.len()),
            RegexKindNode::Not(r) => RegexHeadNode::Not(r),
        }
    }
    pub open spec fn transition_node_head(node: TransitionNode) -> TransitionHeadNode {
        match node {
            TransitionNode::Const(r) => TransitionHeadNode::Const(r), TransitionNode::If(t, a, b) => TransitionHeadNode::If(t, a, b),
            TransitionNode::Union(cs) => TransitionHeadNode::Union(cs.len()), TransitionNode::Intersect(cs) => TransitionHeadNode::Intersect(cs.len()),
            TransitionNode::Not(t) => TransitionHeadNode::Not(t), TransitionNode::Prepend(t, rs) => TransitionHeadNode::Prepend(t, rs.len()),
        }
    }
    pub open spec fn test_node_child(node: TestNode, i: nat) -> Option<nat> {
        match node { TestNode::And(cs) | TestNode::Or(cs) => if i < cs.len() { Some(cs[i as int]) } else { None }, _ => None }
    }
    pub open spec fn regex_node_child(node: RegexKindNode, i: nat) -> Option<nat> {
        match node { RegexKindNode::Union(cs) | RegexKindNode::Concat(cs) | RegexKindNode::Intersect(cs) => if i < cs.len() { Some(cs[i as int]) } else { None }, _ => None }
    }
    pub open spec fn transition_node_child(node: TransitionNode, i: nat) -> Option<nat> {
        match node { TransitionNode::Union(cs) | TransitionNode::Intersect(cs) => if i < cs.len() { Some(cs[i as int]) } else { None }, _ => None }
    }
    pub open spec fn transition_node_prefix(node: TransitionNode, i: nat) -> Option<nat> {
        match node { TransitionNode::Prepend(_, cs) => if i < cs.len() { Some(cs[i as int]) } else { None }, _ => None }
    }

    pub open spec fn bounded(cs: Seq<nat>, bound: nat) -> bool {
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < bound
    }
    pub open spec fn strictly_increasing(cs: Seq<nat>) -> bool {
        forall|i: int, j: int| 0 <= i < j < cs.len() ==> #[trigger] cs[i] < #[trigger] cs[j]
    }
    pub open spec fn nondecreasing(cs: Seq<nat>) -> bool {
        forall|i: int, j: int| 0 <= i < j < cs.len() ==> #[trigger] cs[i] <= #[trigger] cs[j]
    }
    pub open spec fn test_node_wf_at(g: Graph, node: TestNode, bound: nat) -> bool {
        match node {
            TestNode::And(cs) | TestNode::Or(cs) => bounded(cs, bound) && strictly_increasing(cs),
            _ => true,
        }
    }
    pub open spec fn test_node_wf(g: Graph, node: TestNode) -> bool { test_node_wf_at(g, node, g.tests.len()) }
    pub open spec fn regex_kind_wf_at(g: Graph, node: RegexKindNode, bound: nat) -> bool {
        match node {
            RegexKindNode::Test(t) => t < g.tests.len(),
            RegexKindNode::Union(cs) | RegexKindNode::Intersect(cs) => bounded(cs, bound) && strictly_increasing(cs),
            RegexKindNode::Concat(cs) => bounded(cs, bound),
            RegexKindNode::Star(r) | RegexKindNode::Not(r) => r < bound,
            _ => true,
        }
    }
    pub open spec fn transition_node_wf_at(g: Graph, node: TransitionNode, bound: nat) -> bool {
        match node {
            TransitionNode::Const(r) => r < g.regexes.len(),
            TransitionNode::If(t, a, b) => t < g.tests.len() && a < bound && b < bound,
            TransitionNode::Union(cs) | TransitionNode::Intersect(cs) => bounded(cs, bound) && strictly_increasing(cs),
            TransitionNode::Not(t) => t < bound,
            TransitionNode::Prepend(t, rs) => t < bound && bounded(rs, g.regexes.len()),
        }
    }
    pub open spec fn transition_node_wf(g: Graph, node: TransitionNode) -> bool { transition_node_wf_at(g, node, g.transitions.len()) }

    pub open spec fn lift_test(g: Graph, i: nat) -> Test
        decreases i, 1nat,
    {
        if i >= g.tests.len() { Test::False } else {
            match g.tests[i as int] {
                TestNode::True => Test::True, TestNode::False => Test::False, TestNode::Atom(p, b) => Test::Atom(p, b),
                TestNode::And(cs) => Test::And(lift_tests(g, cs, i)), TestNode::Or(cs) => Test::Or(lift_tests(g, cs, i)),
            }
        }
    }
    pub open spec fn lift_tests(g: Graph, cs: Seq<nat>, bound: nat) -> Seq<Test>
        decreases bound, 0nat,
    {
        Seq::new(cs.len(), |j: int| if 0 <= j < cs.len() && cs[j] < bound { lift_test(g, cs[j]) } else { Test::False })
    }
    pub open spec fn lift_regex(g: Graph, i: nat) -> Regex<Test>
        decreases i, 2nat,
    {
        if i >= g.regexes.len() { Regex::Empty } else { lift_regex_kind_bounded(g, g.regexes[i as int].kind, i) }
    }
    pub open spec fn lift_regex_kind_bounded(g: Graph, node: RegexKindNode, bound: nat) -> Regex<Test>
        decreases bound, 1nat,
    {
        match node {
            RegexKindNode::Empty => Regex::Empty, RegexKindNode::All => Regex::All, RegexKindNode::Epsilon => Regex::Epsilon,
            RegexKindNode::Test(t) => Regex::Test(lift_test(g, t)),
            RegexKindNode::Union(cs) => Regex::Union(lift_regexes_bounded(g, cs, bound)),
            RegexKindNode::Concat(cs) => Regex::Concat(lift_regexes_bounded(g, cs, bound)),
            RegexKindNode::Intersect(cs) => Regex::Intersect(lift_regexes_bounded(g, cs, bound)),
            RegexKindNode::Star(r) => Regex::Star(Box::new(if r < bound { lift_regex(g, r) } else { Regex::Empty })),
            RegexKindNode::Not(r) => Regex::Not(Box::new(if r < bound { lift_regex(g, r) } else { Regex::Empty })),
        }
    }
    pub open spec fn lift_regexes_bounded(g: Graph, cs: Seq<nat>, bound: nat) -> Seq<Regex<Test>>
        decreases bound, 0nat,
    {
        Seq::new(cs.len(), |j: int| if 0 <= j < cs.len() && cs[j] < bound { lift_regex(g, cs[j]) } else { Regex::Empty })
    }
    pub open spec fn lift_regex_kind(g: Graph, node: RegexKindNode) -> Regex<Test> { lift_regex_kind_bounded(g, node, g.regexes.len()) }
    pub open spec fn lift_regexes(g: Graph, cs: Seq<nat>) -> Seq<Regex<Test>> {
        Seq::new(cs.len(), |j: int| lift_regex(g, cs[j]))
    }
    pub open spec fn lift_transition(g: Graph, i: nat) -> Transition<Test>
        decreases i, 1nat,
    {
        if i >= g.transitions.len() { Transition::Const(Regex::Empty) } else {
            match g.transitions[i as int] {
                TransitionNode::Const(r) => Transition::Const(lift_regex(g, r)),
                TransitionNode::If(t, a, b) => Transition::If(lift_test(g, t),
                    Box::new(if a < i { lift_transition(g, a) } else { Transition::Const(Regex::Empty) }),
                    Box::new(if b < i { lift_transition(g, b) } else { Transition::Const(Regex::Empty) })),
                TransitionNode::Union(cs) => Transition::Union(lift_transitions(g, cs, i)),
                TransitionNode::Intersect(cs) => Transition::Intersect(lift_transitions(g, cs, i)),
                TransitionNode::Not(t) => Transition::Not(Box::new(if t < i { lift_transition(g, t) } else { Transition::Const(Regex::Empty) })),
                TransitionNode::Prepend(t, rs) => Transition::Prepend(
                    Box::new(if t < i { lift_transition(g, t) } else { Transition::Const(Regex::Empty) }), lift_regexes(g, rs)),
            }
        }
    }
    pub open spec fn lift_transitions(g: Graph, cs: Seq<nat>, bound: nat) -> Seq<Transition<Test>>
        decreases bound, 0nat,
    {
        Seq::new(cs.len(), |j: int| if 0 <= j < cs.len() && cs[j] < bound { lift_transition(g, cs[j]) } else { Transition::Const(Regex::Empty) })
    }

    pub open spec fn regex_node_wf_at(g: Graph, node: RegexNode, bound: nat) -> bool {
        regex_kind_wf_at(g, node.kind, bound)
            && node.nullable == language::nullable(lift_regex_kind_bounded(g, node.kind, bound))
    }
    pub open spec fn regex_node_wf(g: Graph, node: RegexNode) -> bool { regex_node_wf_at(g, node, g.regexes.len()) }
    pub open spec fn tables_wf(g: Graph) -> bool {
        (forall|i: int| 0 <= i < g.tests.len() ==> test_node_wf_at(g, #[trigger] g.tests[i], i as nat))
        && (forall|i: int| 0 <= i < g.regexes.len() ==> regex_node_wf_at(g, #[trigger] g.regexes[i], i as nat))
        && (forall|i: int| 0 <= i < g.transitions.len() ==> transition_node_wf_at(g, #[trigger] g.transitions[i], i as nat))
    }
    pub open spec fn constants_wf(g: Graph) -> bool {
        let c = g.constants;
        c.test_true < g.tests.len() && g.tests[c.test_true as int] == TestNode::True
        && c.test_false < g.tests.len() && g.tests[c.test_false as int] == TestNode::False
        && c.empty < g.regexes.len() && g.regexes[c.empty as int] == (RegexNode { kind: RegexKindNode::Empty, nullable: false })
        && c.all < g.regexes.len() && g.regexes[c.all as int] == (RegexNode { kind: RegexKindNode::All, nullable: true })
        && c.epsilon < g.regexes.len() && g.regexes[c.epsilon as int] == (RegexNode { kind: RegexKindNode::Epsilon, nullable: true })
        && c.transition_empty < g.transitions.len() && g.transitions[c.transition_empty as int] == TransitionNode::Const(c.empty)
        && c.transition_all < g.transitions.len() && g.transitions[c.transition_all as int] == TransitionNode::Const(c.all)
        && c.transition_epsilon < g.transitions.len() && g.transitions[c.transition_epsilon as int] == TransitionNode::Const(c.epsilon)
    }
    pub open spec fn unique_nodes(g: Graph) -> bool {
        g.tests.no_duplicates() && g.regexes.no_duplicates() && g.transitions.no_duplicates()
    }
    #[verifier::opaque]
    pub open spec fn graph_wf(g: Graph) -> bool { tables_wf(g) && constants_wf(g) && unique_nodes(g) }

    pub proof fn lemma_graph_wf_elim(g: Graph)
        requires graph_wf(g),
        ensures tables_wf(g), constants_wf(g), unique_nodes(g),
    { reveal(graph_wf); }

    pub proof fn lemma_graph_wf_intro(g: Graph)
        requires tables_wf(g), constants_wf(g), unique_nodes(g),
        ensures graph_wf(g),
    { reveal(graph_wf); }

    pub proof fn lemma_graph_test_wf(g: Graph, id: nat)
        requires graph_wf(g), id < g.tests.len(),
        ensures test_node_wf_at(g, g.tests[id as int], id),
    { reveal(graph_wf); }

    pub proof fn lemma_graph_regex_wf(g: Graph, id: nat)
        requires graph_wf(g), id < g.regexes.len(),
        ensures regex_node_wf_at(g, g.regexes[id as int], id),
            g.regexes[id as int].nullable == language::nullable(lift_regex(g, id)),
    { reveal(graph_wf); }

    pub proof fn lemma_graph_transition_wf(g: Graph, id: nat)
        requires graph_wf(g), id < g.transitions.len(),
        ensures transition_node_wf_at(g, g.transitions[id as int], id),
    { reveal(graph_wf); }

    pub open spec fn tables_extend(old: Graph, new: Graph) -> bool {
        old.tests.is_prefix_of(new.tests) && old.regexes.is_prefix_of(new.regexes) && old.transitions.is_prefix_of(new.transitions)
    }
    pub open spec fn graph_extends(old: Graph, new: Graph) -> bool { tables_extend(old, new) && old.constants == new.constants }
    pub open spec fn primitive_holds(theta: Subst, p: Primitive, e: EventView) -> bool {
        match p {
            Primitive::Eq(field, term) => field.0 < e.len() && match term {
                GTerm::Constant(c) => language::field_value(e, field) == c,
                GTerm::Absent => language::field_value(e, field) == 0,
                GTerm::Variable(v) => v.0 < theta.len()
                    && language::field_value(e, field) == language::field_value(theta, v),
            },
        }
    }
    pub open spec fn test_holds(theta: Subst, t: Test, e: EventView) -> bool
        decreases t,
    {
        match t {
            Test::True => true, Test::False => false, Test::Atom(p, positive) => primitive_holds(theta, p, e) == positive,
            Test::And(cs) => forall|i: int| 0 <= i < cs.len() ==> test_holds(theta, cs[i], e),
            Test::Or(cs) => exists|i: int| 0 <= i < cs.len() && test_holds(theta, cs[i], e),
        }
    }
    pub open spec fn gsem(theta: Subst) -> spec_fn(Test, EventView) -> bool { |t: Test, e: EventView| test_holds(theta, t, e) }
    pub open spec fn regex_lang(g: Graph, theta: Subst, i: nat, word: Seq<EventView>) -> bool {
        language::numeric_lang(gsem(theta), lift_regex(g, i), word)
    }
    pub open spec fn atom_ids_wf(g: Graph, ids: Seq<TestId>) -> bool {
        strictly_increasing(test_ids(ids))
        && forall|i: int| 0 <= i < ids.len() ==> ids[i]@ < g.tests.len()
            && #[trigger] g.tests[ids[i]@ as int] matches TestNode::Atom(_, true)
    }

    pub open spec fn atom_prefix_wf(g: Graph, ids: Seq<TestId>, n: nat) -> bool {
        n <= ids.len()
        && (forall|i: int| 0 <= i < n ==> ids[i]@ < g.tests.len()
            && #[trigger] g.tests[ids[i]@ as int] matches TestNode::Atom(_, true))
        && (forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] ids[i]@ < #[trigger] ids[j]@)
    }

    pub proof fn lemma_constant_atoms_disjoint(theta: Subst, field: Component, a: nat, b: nat, event: EventView)
        requires a != b,
        ensures !(primitive_holds(theta, Primitive::Eq(field, GTerm::Constant(a)), event)
            && primitive_holds(theta, Primitive::Eq(field, GTerm::Constant(b)), event)),
    {}

    pub proof fn lemma_lift_test_stable(a: Graph, b: Graph, i: nat)
        requires tables_extend(a, b), i < a.tests.len(),
        ensures lift_test(a, i) == lift_test(b, i),
        decreases i,
    {
        assert(a.tests[i as int] == b.tests[i as int]);
        match a.tests[i as int] {
            TestNode::And(cs) | TestNode::Or(cs) => {
                assert forall|j: int| 0 <= j < cs.len()
                    implies lift_tests(a, cs, i)[j] == lift_tests(b, cs, i)[j] by {
                    if cs[j] < i { lemma_lift_test_stable(a, b, cs[j]); }
                }
                assert(lift_tests(a, cs, i) =~= lift_tests(b, cs, i));
            },
            _ => {},
        }
    }

    pub proof fn lemma_lift_regex_stable(a: Graph, b: Graph, i: nat)
        requires tables_wf(a), tables_extend(a, b), i < a.regexes.len(),
        ensures lift_regex(a, i) == lift_regex(b, i),
        decreases i, 2nat,
    {
        assert(a.regexes[i as int] == b.regexes[i as int]);
        lemma_lift_regex_kind_stable(a, b, a.regexes[i as int].kind, i);
    }

    pub proof fn lemma_lift_regex_kind_stable(a: Graph, b: Graph, node: RegexKindNode, bound: nat)
        requires tables_wf(a), tables_extend(a, b), bound <= a.regexes.len(), regex_kind_wf_at(a, node, bound),
        ensures lift_regex_kind_bounded(a, node, bound) == lift_regex_kind_bounded(b, node, bound),
        decreases bound, 1nat,
    {
        match node {
            RegexKindNode::Test(t) => { lemma_lift_test_stable(a, b, t); },
            RegexKindNode::Star(r) | RegexKindNode::Not(r) => { lemma_lift_regex_stable(a, b, r); },
            RegexKindNode::Union(cs) | RegexKindNode::Concat(cs) | RegexKindNode::Intersect(cs) => {
                assert forall|j: int| 0 <= j < cs.len()
                    implies lift_regexes_bounded(a, cs, bound)[j] == lift_regexes_bounded(b, cs, bound)[j] by {
                    lemma_lift_regex_stable(a, b, cs[j]);
                }
                assert(lift_regexes_bounded(a, cs, bound) =~= lift_regexes_bounded(b, cs, bound));
            },
            _ => {},
        }
    }

    pub proof fn lemma_lift_transition_stable(a: Graph, b: Graph, i: nat)
        requires tables_wf(a), tables_extend(a, b), i < a.transitions.len(),
        ensures lift_transition(a, i) == lift_transition(b, i),
        decreases i,
    {
        assert(a.transitions[i as int] == b.transitions[i as int]);
        match a.transitions[i as int] {
            TransitionNode::Const(r) => { lemma_lift_regex_stable(a, b, r); },
            TransitionNode::If(t, x, y) => {
                lemma_lift_test_stable(a, b, t);
                lemma_lift_transition_stable(a, b, x);
                lemma_lift_transition_stable(a, b, y);
            },
            TransitionNode::Not(t) => { lemma_lift_transition_stable(a, b, t); },
            TransitionNode::Union(cs) | TransitionNode::Intersect(cs) => {
                assert forall|j: int| 0 <= j < cs.len()
                    implies lift_transitions(a, cs, i)[j] == lift_transitions(b, cs, i)[j] by {
                    lemma_lift_transition_stable(a, b, cs[j]);
                }
                assert(lift_transitions(a, cs, i) =~= lift_transitions(b, cs, i));
            },
            TransitionNode::Prepend(t, rs) => {
                lemma_lift_transition_stable(a, b, t);
                assert forall|j: int| 0 <= j < rs.len()
                    implies lift_regexes(a, rs)[j] == lift_regexes(b, rs)[j] by {
                    lemma_lift_regex_stable(a, b, rs[j]);
                }
                assert(lift_regexes(a, rs) =~= lift_regexes(b, rs));
            },
        }
    }

    pub proof fn lemma_lift_stable_under_extends(a: Graph, b: Graph)
        requires tables_wf(a), tables_extend(a, b),
        ensures
            forall|i: nat| i < a.tests.len() ==> lift_test(a, i) == lift_test(b, i),
            forall|i: nat| i < a.regexes.len() ==> lift_regex(a, i) == lift_regex(b, i),
            forall|i: nat| i < a.transitions.len() ==> lift_transition(a, i) == lift_transition(b, i),
    {
        assert forall|i: nat| i < a.tests.len() implies lift_test(a, i) == lift_test(b, i) by { lemma_lift_test_stable(a, b, i); }
        assert forall|i: nat| i < a.regexes.len() implies lift_regex(a, i) == lift_regex(b, i) by { lemma_lift_regex_stable(a, b, i); }
        assert forall|i: nat| i < a.transitions.len() implies lift_transition(a, i) == lift_transition(b, i) by { lemma_lift_transition_stable(a, b, i); }
    }

    pub proof fn lemma_old_nodes_wf_under_extends(a: Graph, b: Graph)
        requires tables_wf(a), tables_extend(a, b),
        ensures
            forall|i: int| 0 <= i < a.tests.len() ==> test_node_wf_at(b, #[trigger] a.tests[i], i as nat),
            forall|i: int| 0 <= i < a.regexes.len() ==> regex_node_wf_at(b, #[trigger] a.regexes[i], i as nat),
            forall|i: int| 0 <= i < a.transitions.len() ==> transition_node_wf_at(b, #[trigger] a.transitions[i], i as nat),
    {
        assert forall|i: int| 0 <= i < a.regexes.len()
            implies regex_node_wf_at(b, #[trigger] a.regexes[i], i as nat) by {
            lemma_lift_regex_kind_stable(a, b, a.regexes[i].kind, i as nat);
        }
        assert forall|i: int| 0 <= i < a.transitions.len()
            implies transition_node_wf_at(b, #[trigger] a.transitions[i], i as nat) by {
            match a.transitions[i] {
                TransitionNode::Prepend(_, rs) => {
                    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] < b.regexes.len() by {}
                },
                _ => {},
            }
        }
    }

    pub open spec fn append_test(g: Graph, node: TestNode) -> Graph { Graph { tests: g.tests.push(node), ..g } }
    pub open spec fn append_regex(g: Graph, node: RegexNode) -> Graph { Graph { regexes: g.regexes.push(node), ..g } }
    pub open spec fn append_transition(g: Graph, node: TransitionNode) -> Graph { Graph { transitions: g.transitions.push(node), ..g } }

    pub proof fn lemma_constants_stable(a: Graph, b: Graph)
        requires constants_wf(a), graph_extends(a, b),
        ensures constants_wf(b),
    {}

    pub proof fn lemma_tables_wf_append_test(g: Graph, node: TestNode)
        requires tables_wf(g), test_node_wf(g, node),
        ensures tables_wf(append_test(g, node)), graph_extends(g, append_test(g, node)),
            graph_wf(g) && !g.tests.contains(node) ==> graph_wf(append_test(g, node)),
    {
        reveal(graph_wf);
        let next = append_test(g, node);
        lemma_old_nodes_wf_under_extends(g, next);
        assert forall|i: int| 0 <= i < next.tests.len()
            implies test_node_wf_at(next, #[trigger] next.tests[i], i as nat) by {
            if i == g.tests.len() {} else { assert(next.tests[i] == g.tests[i]); }
        }
        if constants_wf(g) { lemma_constants_stable(g, next); }
    }

    pub proof fn lemma_tables_wf_append_regex(g: Graph, node: RegexNode)
        requires tables_wf(g), regex_node_wf(g, node),
        ensures tables_wf(append_regex(g, node)), graph_extends(g, append_regex(g, node)),
            graph_wf(g) && !g.regexes.contains(node) ==> graph_wf(append_regex(g, node)),
    {
        reveal(graph_wf);
        let next = append_regex(g, node);
        lemma_old_nodes_wf_under_extends(g, next);
        lemma_lift_regex_kind_stable(g, next, node.kind, g.regexes.len());
        assert forall|i: int| 0 <= i < next.regexes.len()
            implies regex_node_wf_at(next, #[trigger] next.regexes[i], i as nat) by {
            if i == g.regexes.len() {} else { assert(next.regexes[i] == g.regexes[i]); }
        }
        if constants_wf(g) { lemma_constants_stable(g, next); }
    }

    pub proof fn lemma_tables_wf_append_transition(g: Graph, node: TransitionNode)
        requires tables_wf(g), transition_node_wf(g, node),
        ensures tables_wf(append_transition(g, node)), graph_extends(g, append_transition(g, node)),
            graph_wf(g) && !g.transitions.contains(node) ==> graph_wf(append_transition(g, node)),
    {
        reveal(graph_wf);
        let next = append_transition(g, node);
        lemma_old_nodes_wf_under_extends(g, next);
        assert forall|i: int| 0 <= i < next.transitions.len()
            implies transition_node_wf_at(next, #[trigger] next.transitions[i], i as nat) by {
            if i == g.transitions.len() {} else { assert(next.transitions[i] == g.transitions[i]); }
        }
        if constants_wf(g) { lemma_constants_stable(g, next); }
    }

    }
}

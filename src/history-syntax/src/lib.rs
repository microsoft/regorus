#![no_std]
// Verus generates erased unsafe scaffolding for native specifications.
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene, allocator_api))]
#![cfg_attr(docsrs, feature(doc_cfg))]

extern crate alloc;
#[cfg(any(feature = "std", test))]
extern crate std;

pub mod key_hash;
pub mod record;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod syntax;
#[cfg(verus_keep_ghost)]
pub mod verify;

pub use key_hash::KeyHash;
pub use record::{Record, Ty, Value};
pub use syntax::{
    AtomPattern, Comparison, Component, Head, MAX_ARITY, Pattern, RegexExpr, Rule, RuleMode,
    TestExpr,
};

//! Laws needed by the numeric kernel's hash-table keys.

use history_syntax::KeyHash;
use history_syntax::key_hash::specs::KeyHashSpec;
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec;

verus! {

/// `eq_spec` is an equivalence relation on `T`.
pub open spec fn eq_equivalence<T: PartialEq>() -> bool {
    &&& forall|a: T| #[trigger] a.eq_spec(&a)
    &&& forall|a: T, b: T| #[trigger] a.eq_spec(&b) == b.eq_spec(&a)
    &&& forall|a: T, b: T, c: T| #[trigger] a.eq_spec(&b) && #[trigger] b.eq_spec(&c) ==> a.eq_spec(&c)
}

/// `hash_spec` is constant on `eq_spec` classes, so a table keyed by it is a map on those classes.
/// Proved per key type in `junco_core::verify::keys`.
pub open spec fn hash_respects_eq<K: PartialEq + KeyHash>() -> bool {
    forall|a: K, b: K| #[trigger] a.eq_spec(&b) ==> a.hash_spec() == b.hash_spec()
}

/// What a hash-container key must satisfy: `Eq` agrees with `eq_spec`, which is an equivalence,
/// and `key_hash` agrees with `hash_spec`, which respects `eq_spec`.
pub open spec fn key_laws<K: Eq + KeyHash>() -> bool {
    K::obeys_eq_spec() && eq_equivalence::<K>() && K::obeys_hash_spec() && hash_respects_eq::<K>()
}

} // verus!

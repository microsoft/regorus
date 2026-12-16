// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// Specification of the total order implemented by `Value`'s `Ord`.
//
// `compare_frames` compares arrays element by element, sets in sorted element
// order, and objects in sorted key order, entry by entry and key before value.
// This module models that order by mapping each `ValueView` to a canonical
// tree (`CanonView`) in which sets and objects become sorted sequences, and
// comparing canonical trees lexicographically.

use vstd::prelude::*;

verus! {

use core::cmp::Ordering;
use crate::value::Value;
use super::number_proofs::reverse_ordering;
use super::number_specs::NumberView;
use super::value_specs::ValueView;
use vstd::arithmetic::power2::pow2;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};

#[verifier::accept_recursive_types]
pub enum CanonView {
    Null,
    Bool(bool),
    // (`NumberView::cmp_rank`, `number_key`)
    Number(int, int),
    // UTF-8 bytes
    String(Seq<u8>),
    Array(Seq<CanonView>),
    // Elements in increasing order
    Set(Seq<CanonView>),
    // `[key, value]` arrays in increasing key order
    Object(Seq<CanonView>),
    Undefined,
}

impl CanonView {
    pub open spec fn rank(self) -> int {
        match self {
            CanonView::Null => 0,
            CanonView::Bool(_) => 1,
            CanonView::Number(..) => 2,
            CanonView::String(_) => 3,
            CanonView::Array(_) => 4,
            CanonView::Set(_) => 5,
            CanonView::Object(_) => 6,
            CanonView::Undefined => 7,
        }
    }
}

pub open spec fn cmp_int(a: int, b: int) -> Ordering {
    if a < b {
        Ordering::Less
    } else if a > b {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

// Lexicographic order on byte strings, as implemented by `[u8]` and `str`.
pub open spec fn bytes_cmp(a: Seq<u8>, b: Seq<u8>) -> Ordering
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        cmp_int(a.len() as int, b.len() as int)
    } else if a[0] != b[0] {
        cmp_int(a[0] as int, b[0] as int)
    } else {
        bytes_cmp(a.drop_first(), b.drop_first())
    }
}

pub open spec fn canon_cmp(a: CanonView, b: CanonView) -> Ordering
    decreases a,
{
    match (a, b) {
        (CanonView::Null, CanonView::Null) => Ordering::Equal,
        (CanonView::Undefined, CanonView::Undefined) => Ordering::Equal,
        (CanonView::Bool(x), CanonView::Bool(y)) => cmp_int(
            if x { 1 } else { 0 },
            if y { 1 } else { 0 },
        ),
        (CanonView::Number(xr, xk), CanonView::Number(yr, yk)) => if xr != yr {
            cmp_int(xr, yr)
        } else {
            cmp_int(xk, yk)
        },
        (CanonView::String(x), CanonView::String(y)) => bytes_cmp(x, y),
        (CanonView::Array(x), CanonView::Array(y)) => canon_seq_cmp(x, y),
        (CanonView::Set(x), CanonView::Set(y)) => canon_seq_cmp(x, y),
        (CanonView::Object(x), CanonView::Object(y)) => canon_seq_cmp(x, y),
        _ => cmp_int(a.rank(), b.rank()),
    }
}

pub open spec fn canon_seq_cmp(x: Seq<CanonView>, y: Seq<CanonView>) -> Ordering
    decreases x,
{
    if x.len() == 0 || y.len() == 0 {
        cmp_int(x.len() as int, y.len() as int)
    } else if canon_cmp(x[0], y[0]) != Ordering::Equal {
        canon_cmp(x[0], y[0])
    } else {
        canon_seq_cmp(x.drop_first(), y.drop_first())
    }
}

// ---- byte-string laws ----

pub proof fn lemma_bytes_cmp_refl(a: Seq<u8>)
    ensures
        bytes_cmp(a, a) == Ordering::Equal,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bytes_cmp_refl(a.drop_first());
    }
}

pub proof fn lemma_bytes_cmp_antisym(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(a, b) == reverse_ordering(bytes_cmp(b, a)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_bytes_cmp_antisym(a.drop_first(), b.drop_first());
    }
}

pub proof fn lemma_bytes_cmp_equal(a: Seq<u8>, b: Seq<u8>)
    requires
        bytes_cmp(a, b) == Ordering::Equal,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_bytes_cmp_equal(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

pub proof fn lemma_bytes_cmp_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        bytes_cmp(a, b) == Ordering::Less,
        bytes_cmp(b, c) == Ordering::Less,
    ensures
        bytes_cmp(a, c) == Ordering::Less,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_bytes_cmp_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

// If two byte strings agree on a common prefix, their comparison is the
// comparison of their suffixes.
pub proof fn lemma_bytes_cmp_skip(x: Seq<u8>, y: Seq<u8>, p: int)
    requires
        0 <= p <= x.len(),
        p <= y.len(),
        x.take(p) == y.take(p),
    ensures
        bytes_cmp(x, y) == bytes_cmp(x.skip(p), y.skip(p)),
    decreases p,
{
    if p > 0 {
        assert(x[0] == x.take(p)[0]);
        assert(y[0] == y.take(p)[0]);
        assert(x.drop_first().take(p - 1) =~= x.take(p).drop_first());
        assert(y.drop_first().take(p - 1) =~= y.take(p).drop_first());
        lemma_bytes_cmp_skip(x.drop_first(), y.drop_first(), p - 1);
        assert(x.drop_first().skip(p - 1) =~= x.skip(p));
        assert(y.drop_first().skip(p - 1) =~= y.skip(p));
    } else {
        assert(x.skip(0) =~= x);
        assert(y.skip(0) =~= y);
    }
}

pub open spec fn min_len(s: Seq<u8>, k: int) -> int {
    if k < s.len() {
        k
    } else {
        s.len() as int
    }
}

// A non-Equal comparison of bounded prefixes decides the whole comparison.
pub proof fn lemma_bytes_cmp_take(x: Seq<u8>, y: Seq<u8>, k: int)
    requires
        0 <= k,
        bytes_cmp(x.take(min_len(x, k)), y.take(min_len(y, k))) != Ordering::Equal,
    ensures
        bytes_cmp(x, y) == bytes_cmp(x.take(min_len(x, k)), y.take(min_len(y, k))),
    decreases k,
{
    let xs = x.take(min_len(x, k));
    let ys = y.take(min_len(y, k));
    if k == 0 {
        assert(xs.len() == 0 && ys.len() == 0);
    } else if x.len() == 0 || y.len() == 0 {
    } else {
        assert(xs[0] == x[0]);
        assert(ys[0] == y[0]);
        if x[0] == y[0] {
            let x1 = x.drop_first();
            let y1 = y.drop_first();
            assert(xs.drop_first() =~= x1.take(min_len(x1, k - 1)));
            assert(ys.drop_first() =~= y1.take(min_len(y1, k - 1)));
            lemma_bytes_cmp_take(x1, y1, k - 1);
        }
    }
}

// A prefix compares by length.
pub proof fn lemma_bytes_cmp_prefix(x: Seq<u8>, y: Seq<u8>)
    requires
        x.len() <= y.len(),
        x == y.take(x.len() as int),
    ensures
        bytes_cmp(x, y) == cmp_int(x.len() as int, y.len() as int),
    decreases x.len(),
{
    if x.len() > 0 {
        assert(x[0] == y[0]);
        assert(x.drop_first() =~= y.drop_first().take(x.len() - 1));
        lemma_bytes_cmp_prefix(x.drop_first(), y.drop_first());
    }
}

// ---- canonical-tree laws ----

pub proof fn lemma_canon_cmp_refl(a: CanonView)
    ensures
        canon_cmp(a, a) == Ordering::Equal,
    decreases a,
{
    match a {
        CanonView::String(x) => lemma_bytes_cmp_refl(x),
        CanonView::Array(x) => lemma_canon_seq_cmp_refl(x),
        CanonView::Set(x) => lemma_canon_seq_cmp_refl(x),
        CanonView::Object(x) => lemma_canon_seq_cmp_refl(x),
        _ => {},
    }
}

pub proof fn lemma_canon_seq_cmp_refl(x: Seq<CanonView>)
    ensures
        canon_seq_cmp(x, x) == Ordering::Equal,
    decreases x,
{
    if x.len() > 0 {
        lemma_canon_cmp_refl(x[0]);
        lemma_canon_seq_cmp_refl(x.drop_first());
    }
}

pub proof fn lemma_canon_cmp_antisym(a: CanonView, b: CanonView)
    ensures
        canon_cmp(a, b) == reverse_ordering(canon_cmp(b, a)),
    decreases a,
{
    match (a, b) {
        (CanonView::String(x), CanonView::String(y)) => lemma_bytes_cmp_antisym(x, y),
        (CanonView::Array(x), CanonView::Array(y)) => lemma_canon_seq_cmp_antisym(x, y),
        (CanonView::Set(x), CanonView::Set(y)) => lemma_canon_seq_cmp_antisym(x, y),
        (CanonView::Object(x), CanonView::Object(y)) => lemma_canon_seq_cmp_antisym(x, y),
        _ => {},
    }
}

pub proof fn lemma_canon_seq_cmp_antisym(x: Seq<CanonView>, y: Seq<CanonView>)
    ensures
        canon_seq_cmp(x, y) == reverse_ordering(canon_seq_cmp(y, x)),
    decreases x,
{
    if x.len() > 0 && y.len() > 0 {
        lemma_canon_cmp_antisym(x[0], y[0]);
        lemma_canon_seq_cmp_antisym(x.drop_first(), y.drop_first());
    }
}

pub proof fn lemma_canon_cmp_equal(a: CanonView, b: CanonView)
    requires
        canon_cmp(a, b) == Ordering::Equal,
    ensures
        a == b,
    decreases a,
{
    match (a, b) {
        (CanonView::String(x), CanonView::String(y)) => lemma_bytes_cmp_equal(x, y),
        (CanonView::Array(x), CanonView::Array(y)) => lemma_canon_seq_cmp_equal(x, y),
        (CanonView::Set(x), CanonView::Set(y)) => lemma_canon_seq_cmp_equal(x, y),
        (CanonView::Object(x), CanonView::Object(y)) => lemma_canon_seq_cmp_equal(x, y),
        _ => {},
    }
}

pub proof fn lemma_canon_seq_cmp_equal(x: Seq<CanonView>, y: Seq<CanonView>)
    requires
        canon_seq_cmp(x, y) == Ordering::Equal,
    ensures
        x == y,
    decreases x,
{
    if x.len() > 0 && y.len() > 0 {
        lemma_canon_cmp_equal(x[0], y[0]);
        lemma_canon_seq_cmp_equal(x.drop_first(), y.drop_first());
        assert(x =~= seq![x[0]] + x.drop_first());
        assert(y =~= seq![y[0]] + y.drop_first());
    } else {
        assert(x =~= y);
    }
}

pub proof fn lemma_canon_cmp_trans(a: CanonView, b: CanonView, c: CanonView)
    requires
        canon_cmp(a, b) == Ordering::Less,
        canon_cmp(b, c) == Ordering::Less,
    ensures
        canon_cmp(a, c) == Ordering::Less,
    decreases a,
{
    match (a, b, c) {
        (CanonView::String(x), CanonView::String(y), CanonView::String(z)) => {
            lemma_bytes_cmp_trans(x, y, z)
        },
        (CanonView::Array(x), CanonView::Array(y), CanonView::Array(z)) => {
            lemma_canon_seq_cmp_trans(x, y, z)
        },
        (CanonView::Set(x), CanonView::Set(y), CanonView::Set(z)) => {
            lemma_canon_seq_cmp_trans(x, y, z)
        },
        (CanonView::Object(x), CanonView::Object(y), CanonView::Object(z)) => {
            lemma_canon_seq_cmp_trans(x, y, z)
        },
        _ => {},
    }
}

pub proof fn lemma_canon_seq_cmp_trans(x: Seq<CanonView>, y: Seq<CanonView>, z: Seq<CanonView>)
    requires
        canon_seq_cmp(x, y) == Ordering::Less,
        canon_seq_cmp(y, z) == Ordering::Less,
    ensures
        canon_seq_cmp(x, z) == Ordering::Less,
    decreases x,
{
    if x.len() > 0 && y.len() > 0 && z.len() > 0 {
        let h = canon_cmp(x[0], y[0]);
        let g = canon_cmp(y[0], z[0]);
        if h == Ordering::Equal {
            lemma_canon_cmp_equal(x[0], y[0]);
        }
        if g == Ordering::Equal {
            lemma_canon_cmp_equal(y[0], z[0]);
        }
        if h == Ordering::Less && g == Ordering::Less {
            lemma_canon_cmp_trans(x[0], y[0], z[0]);
        }
        if h == Ordering::Equal && g == Ordering::Equal {
            lemma_canon_seq_cmp_trans(x.drop_first(), y.drop_first(), z.drop_first());
        }
    }
}

// ---- canonical sorting of sets ----

#[verifier::opaque]
pub open spec fn canon_sorted(t: Seq<CanonView>) -> bool {
    forall|i: int, j: int|
        #![trigger t[i], t[j]]
        0 <= i < j < t.len() ==> canon_cmp(t[i], t[j]) == Ordering::Less
}

// The unique strictly increasing enumeration of `s` (see `lemma_sort_canon`).
#[verifier::opaque]
pub open spec fn sort_canon(s: Set<CanonView>) -> Seq<CanonView> {
    if exists|t: Seq<CanonView>| t.to_set() == s && canon_sorted(t) {
        choose|t: Seq<CanonView>| t.to_set() == s && canon_sorted(t)
    } else {
        Seq::empty()
    }
}

pub proof fn lemma_canon_sorted_no_duplicates(t: Seq<CanonView>)
    requires
        canon_sorted(t),
    ensures
        t.no_duplicates(),
{
    reveal(canon_sorted);
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i]
        != t[j] by {
        if i < j {
            lemma_canon_cmp_refl(t[i]);
        } else {
            lemma_canon_cmp_refl(t[j]);
        }
    }
}

// A nonempty set has a least element.
proof fn lemma_canon_set_min(s: Set<CanonView>) -> (m: CanonView)
    requires
        s.len() > 0,
    ensures
        s.contains(m),
        forall|y: CanonView| #[trigger] s.contains(y) && y != m ==> canon_cmp(m, y) == Ordering::Less,
    decreases s.len(),
{
    let x = s.choose();
    let rest = s.remove(x);
    if rest.len() == 0 {
        assert forall|y: CanonView| #[trigger] s.contains(y) && y != x implies canon_cmp(x, y)
            == Ordering::Less by {
            assert(rest.contains(y));
        }
        x
    } else {
        let m = lemma_canon_set_min(rest);
        if canon_cmp(x, m) == Ordering::Less {
            assert forall|y: CanonView| #[trigger] s.contains(y) && y != x implies canon_cmp(x, y)
                == Ordering::Less by {
                if y != m {
                    assert(rest.contains(y));
                    lemma_canon_cmp_trans(x, m, y);
                }
            }
            x
        } else {
            if canon_cmp(x, m) == Ordering::Equal {
                lemma_canon_cmp_equal(x, m);
            }
            lemma_canon_cmp_antisym(x, m);
            assert forall|y: CanonView| #[trigger] s.contains(y) && y != m implies canon_cmp(m, y)
                == Ordering::Less by {
                if y != x {
                    assert(rest.contains(y));
                }
            }
            m
        }
    }
}

proof fn lemma_canon_sorted_exists(s: Set<CanonView>)
    ensures
        exists|t: Seq<CanonView>| t.to_set() == s && canon_sorted(t) && t.len() == s.len(),
    decreases s.len(),
{
    reveal(canon_sorted);
    if s.len() == 0 {
        let t = Seq::<CanonView>::empty();
        assert(t.to_set() =~= s);
        assert(canon_sorted(t) && t.len() == s.len());
    } else {
        let m = lemma_canon_set_min(s);
        let rest = s.remove(m);
        lemma_canon_sorted_exists(rest);
        let r = choose|t: Seq<CanonView>|
            t.to_set() == rest && canon_sorted(t) && t.len() == rest.len();
        let t = seq![m].add(r);
        assert(t.to_set() =~= s) by {
            assert forall|y: CanonView| #[trigger] t.to_set().contains(y) <==> s.contains(y) by {
                if t.to_set().contains(y) {
                    let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
                    if i > 0 {
                        assert(r[i - 1] == y);
                        assert(r.to_set().contains(y));
                    }
                }
                if s.contains(y) {
                    if y == m {
                        assert(t[0] == y);
                    } else {
                        assert(rest.contains(y));
                        assert(r.to_set().contains(y));
                        let k = choose|k: int| 0 <= k < r.len() && r[k] == y;
                        assert(t[k + 1] == y);
                    }
                }
            }
        }
        assert(canon_sorted(t)) by {
            assert forall|i: int, j: int| 0 <= i < j < t.len() implies #[trigger] canon_cmp(
                t[i],
                t[j],
            ) == Ordering::Less by {
                if i == 0 {
                    assert(r.to_set().contains(r[j - 1]));
                    assert(rest.contains(t[j]));
                } else {
                    assert(t[i] == r[i - 1] && t[j] == r[j - 1]);
                }
            }
        }
    }
}

proof fn lemma_canon_sorted_drop_first(t: Seq<CanonView>)
    requires
        canon_sorted(t),
        t.len() > 0,
    ensures
        canon_sorted(t.drop_first()),
{
    reveal(canon_sorted);
    let r = t.drop_first();
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies #[trigger] canon_cmp(r[i], r[j])
        == Ordering::Less by {
        assert(r[i] == t[i + 1] && r[j] == t[j + 1]);
    }
}

proof fn lemma_canon_sorted_unique(t1: Seq<CanonView>, t2: Seq<CanonView>)
    requires
        canon_sorted(t1),
        canon_sorted(t2),
        t1.to_set() == t2.to_set(),
    ensures
        t1 == t2,
    decreases t1.len(),
{
    reveal(canon_sorted);
    if t1.len() == 0 {
        if t2.len() > 0 {
            assert(t2.to_set().contains(t2[0]));
        }
        assert(t1 =~= t2);
    } else {
        assert(t1.to_set().contains(t1[0]));
        assert(t2.len() > 0);
        assert(t2.to_set().contains(t2[0]));
        if t1[0] != t2[0] {
            let i = choose|i: int| 0 <= i < t2.len() && t2[i] == t1[0];
            let j = choose|j: int| 0 <= j < t1.len() && t1[j] == t2[0];
            assert(canon_cmp(t2[0], t1[0]) == Ordering::Less);
            assert(canon_cmp(t1[0], t2[0]) == Ordering::Less);
            lemma_canon_cmp_antisym(t1[0], t2[0]);
        }
        let r1 = t1.drop_first();
        let r2 = t2.drop_first();
        lemma_canon_sorted_drop_first(t1);
        lemma_canon_sorted_drop_first(t2);
        assert(r1.to_set() =~= r2.to_set()) by {
            assert forall|y: CanonView| #[trigger] r1.to_set().contains(y) implies r2.to_set().contains(
                y,
            ) by {
                let i = choose|i: int| 0 <= i < r1.len() && r1[i] == y;
                assert(t1[i + 1] == y);
                lemma_canon_cmp_refl(y);
                assert(y != t1[0]);
                assert(t2.to_set().contains(y));
                let k = choose|k: int| 0 <= k < t2.len() && t2[k] == y;
                assert(k > 0);
                assert(r2[k - 1] == y);
            }
            assert forall|y: CanonView| #[trigger] r2.to_set().contains(y) implies r1.to_set().contains(
                y,
            ) by {
                let i = choose|i: int| 0 <= i < r2.len() && r2[i] == y;
                assert(t2[i + 1] == y);
                lemma_canon_cmp_refl(y);
                assert(y != t2[0]);
                assert(t1.to_set().contains(y));
                let k = choose|k: int| 0 <= k < t1.len() && t1[k] == y;
                assert(k > 0);
                assert(r1[k - 1] == y);
            }
        }
        lemma_canon_sorted_unique(r1, r2);
        assert(t1 =~= seq![t1[0]] + r1);
        assert(t2 =~= seq![t2[0]] + r2);
    }
}

pub broadcast proof fn lemma_sort_canon(s: Set<CanonView>)
    ensures
        sort_canon(s).to_set() == s,
        canon_sorted(#[trigger] sort_canon(s)),
        sort_canon(s).len() == s.len(),
        sort_canon(s).no_duplicates(),
{
    reveal(sort_canon);
    lemma_canon_sorted_exists(s);
    let t = sort_canon(s);
    let w = choose|w: Seq<CanonView>| w.to_set() == s && canon_sorted(w) && w.len() == s.len();
    lemma_canon_sorted_unique(t, w);
    lemma_canon_sorted_no_duplicates(t);
}

// The canonical sort is the unique strictly increasing enumeration.
pub proof fn lemma_sort_canon_eq(s: Set<CanonView>, t: Seq<CanonView>)
    requires
        t.to_set() == s,
        canon_sorted(t),
    ensures
        sort_canon(s) == t,
{
    lemma_sort_canon(s);
    lemma_canon_sorted_unique(sort_canon(s), t);
}

// ---- canonical form of values ----

// Every finite number is an integer multiple of 2^-1074, so scaling by 2^1074
// orders finite numbers by integers. Non-finite numbers are ordered by rank alone.
pub open spec fn number_key(n: NumberView) -> int {
    if n.cmp_rank() == 0 {
        let magnitude = n.finite_magnitude() * pow2((n.finite_exponent() + 1074) as nat);
        if n.finite_sign() {
            -magnitude
        } else {
            magnitude
        }
    } else {
        0
    }
}

pub proof fn lemma_number_cmp(a: NumberView, b: NumberView)
    ensures
        value_cmp(ValueView::Number(a), ValueView::Number(b)) == a.cmp_values(b),
{
    reveal(canon);
    if a.cmp_rank() == 0 && b.cmp_rank() == 0 {
        let le = a.finite_exponent();
        let re = b.finite_exponent();
        assert(le >= -1074);
        assert(re >= -1074);
        let common = if le < re { le } else { re };
        let scale = pow2((common + 1074) as nat);
        vstd::arithmetic::power2::lemma_pow2_pos((common + 1074) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds(
            (le - common) as nat, (common + 1074) as nat,
        );
        vstd::arithmetic::power2::lemma_pow2_adds(
            (re - common) as nat, (common + 1074) as nat,
        );
        let lm = a.finite_magnitude() * pow2((le - common) as nat);
        let rm = b.finite_magnitude() * pow2((re - common) as nat);
        let lv = if a.finite_sign() { -lm } else { lm };
        let rv = if b.finite_sign() { -rm } else { rm };
        vstd::arithmetic::mul::lemma_mul_is_associative(
            a.finite_magnitude(), pow2((le - common) as nat) as int, scale as int,
        );
        vstd::arithmetic::mul::lemma_mul_is_associative(
            b.finite_magnitude(), pow2((re - common) as nat) as int, scale as int,
        );
        assert(-lm * scale == -(lm * scale)) by (nonlinear_arith);
        assert(-rm * scale == -(rm * scale)) by (nonlinear_arith);
        assert(number_key(a) == lv * scale);
        assert(number_key(b) == rv * scale);
        assert(cmp_int(number_key(a), number_key(b)) == cmp_int(lv, rv))
            by (nonlinear_arith)
            requires
                scale > 0,
                number_key(a) == lv * scale,
                number_key(b) == rv * scale;
    }
}

proof fn lemma_entry_decreases(entry: (ValueView, ValueView))
    ensures
        is_smaller_than(entry.0, entry),
        is_smaller_than(entry.1, entry),
{
}

#[verifier::opaque]
pub open spec fn canon(v: ValueView) -> CanonView
    decreases v,
{
    decreases_by(lemma_canon_decreases);
    match v {
        ValueView::Null => CanonView::Null,
        ValueView::Bool(b) => CanonView::Bool(b),
        ValueView::Number(n) => CanonView::Number(n.cmp_rank(), number_key(n)),
        ValueView::String(s) => CanonView::String(vstd::utf8::encode_utf8(s)),
        ValueView::Array(xs) => CanonView::Array(
            Seq::new(
                xs.len(),
                |i: int| if 0 <= i < xs.len() {
                    canon(xs[i])
                } else {
                    CanonView::Null
                },
            ),
        ),
        ValueView::Set(s) => CanonView::Set(
            sort_canon(
                s.map(
                    |x: ValueView| if s.contains(x) {
                        canon(x)
                    } else {
                        CanonView::Null
                    },
                ),
            ),
        ),
        ValueView::Object(o) => CanonView::Object(
            sort_canon(
                o.map(
                    |e: (ValueView, ValueView)| if o.contains(e) {
                        CanonView::Array(seq![canon(e.0), canon(e.1)])
                    } else {
                        CanonView::Null
                    },
                ),
            ),
        ),
        ValueView::Undefined => CanonView::Undefined,
    }
}

#[verifier::decreases_by]
proof fn lemma_canon_decreases(v: ValueView) {
    if let ValueView::Object(o) = v {
        assert forall|e: (ValueView, ValueView)| o.contains(e) implies #[trigger] is_smaller_than(
            e.0,
            v,
        ) && is_smaller_than(e.1, v) by {
            lemma_entry_decreases(e);
        }
    }
}

// The total order implemented by `Value`'s `Ord`, `PartialOrd`, and `PartialEq`.
pub open spec fn value_cmp(a: ValueView, b: ValueView) -> Ordering {
    canon_cmp(canon(a), canon(b))
}

pub proof fn lemma_value_cmp_ranks(a: ValueView, b: ValueView)
    requires
        a.rank() != b.rank(),
    ensures
        value_cmp(a, b) == cmp_int(a.rank() as int, b.rank() as int),
{
    reveal(canon);
}

pub proof fn lemma_canon_shape(value: ValueView)
    ensures
        canon(value).rank() == value.rank() as int,
        match value {
            ValueView::Null => canon(value) == CanonView::Null,
            ValueView::Bool(b) => canon(value) == CanonView::Bool(b),
            ValueView::Number(_) => canon(value) is Number,
            ValueView::String(characters) =>
                canon(value) == CanonView::String(vstd::utf8::encode_utf8(characters)),
            ValueView::Array(values) => canon(value) is Array
                && (canon(value)->Array_0).len() == values.len(),
            ValueView::Set(_) => canon(value) is Set,
            ValueView::Object(_) => canon(value) is Object,
            ValueView::Undefined => canon(value) == CanonView::Undefined,
        },
{
    reveal(canon);
}

#[verifier::opaque]
pub open spec fn canon_values(values: Seq<&Value>) -> Seq<CanonView> {
    values.map_values(|value: &Value| canon(value@))
}

pub proof fn lemma_canon_values(values: Seq<&Value>)
    ensures
        canon_values(values).len() == values.len(),
        values.len() > 0 ==> canon_values(values)[0] == canon(values[0]@)
            && canon_values(values.drop_first()) == canon_values(values).drop_first(),
{
    reveal(canon_values);
    if values.len() > 0 {
        assert(canon_values(values.drop_first()) =~= canon_values(values).drop_first());
    }
}

pub proof fn lemma_canon_array(values: Seq<ValueView>, enumeration: Seq<&Value>)
    requires
        enumeration.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> #[trigger] enumeration[i]@ == values[i],
    ensures
        canon(ValueView::Array(values)) == CanonView::Array(canon_values(enumeration)),
{
    reveal(canon);
    reveal(canon_values);
    assert((canon(ValueView::Array(values))->Array_0)
        =~= values.map_values(|value: ValueView| canon(value)));
    assert(values.map_values(|value: ValueView| canon(value)) =~= canon_values(enumeration));
}

pub open spec fn canon_entry(key: ValueView, value: ValueView) -> CanonView {
    CanonView::Array(seq![canon(key), canon(value)])
}

pub proof fn lemma_canon_entry_cmp(ak: CanonView, av: CanonView, bk: CanonView, bv: CanonView)
    ensures
        canon_cmp(CanonView::Array(seq![ak, av]), CanonView::Array(seq![bk, bv]))
            == if canon_cmp(ak, bk) != Ordering::Equal {
                canon_cmp(ak, bk)
            } else {
                canon_cmp(av, bv)
            },
{
    reveal_with_fuel(canon_cmp, 3);
    reveal_with_fuel(canon_seq_cmp, 3);
    assert(seq![ak, av].drop_first() =~= seq![av]);
    assert(seq![bk, bv].drop_first() =~= seq![bv]);
    assert(seq![av].drop_first() =~= Seq::<CanonView>::empty());
    assert(seq![bv].drop_first() =~= Seq::<CanonView>::empty());
}

#[verifier::opaque]
pub open spec fn canon_entries(entries: Seq<(&Value, &Value)>) -> Seq<CanonView> {
    entries.map_values(|entry: (&Value, &Value)| canon_entry(entry.0@, entry.1@))
}

pub proof fn lemma_canon_entries(entries: Seq<(&Value, &Value)>)
    ensures
        canon_entries(entries).len() == entries.len(),
        entries.len() > 0 ==>
            canon_entries(entries)[0] == canon_entry(entries[0].0@, entries[0].1@)
                && canon_entries(entries.drop_first()) == canon_entries(entries).drop_first(),
{
    reveal(canon_entries);
    if entries.len() > 0 {
        assert(canon_entries(entries.drop_first()) =~= canon_entries(entries).drop_first());
    }
}

// An injective canonical image also makes the intermediate semantic view injective.
pub proof fn lemma_injective_apply<A, B>(
    source: Set<A>, key: spec_fn(A) -> B, a: A, b: A,
)
    requires
        source.injective_on(key),
        source.contains(a),
        source.contains(b),
        key(a) == key(b),
    ensures
        a == b,
{
}

pub proof fn lemma_injective_map<A, B, C>(
    source: Set<A>,
    view: spec_fn(A) -> B,
    key: spec_fn(B) -> C,
)
    requires
        source.injective_on(|value: A| key(view(value))),
    ensures
        source.map(view).len() == source.len(),
        source.map(view).injective_on(key),
{
    assert(source.injective_on(view)) by {
        assert forall|a: A, b: A|
            source.contains(a) && source.contains(b)
                && #[trigger] view(a) == #[trigger] view(b) implies a == b by {
            assert(key(view(a)) == key(view(b)));
            lemma_injective_apply(source, |value: A| key(view(value)), a, b);
        }
    }
    let image = source.map(view);
    assert(image.injective_on(key)) by {
        assert forall|a: B, b: B|
            image.contains(a) && image.contains(b)
                && #[trigger] key(a) == #[trigger] key(b) implies a == b by {
            let x = choose|x: A| source.contains(x) && view(x) == a;
            let y = choose|y: A| source.contains(y) && view(y) == b;
            assert(key(view(x)) == key(view(y)));
            lemma_injective_apply(source, |value: A| key(view(value)), x, y);
        }
    }
    vstd::set_lib::lemma_map_size(source, image, view);
}

pub proof fn lemma_sorted_image<A>(
    values: Set<A>,
    enumeration: Seq<A>,
    key: spec_fn(A) -> CanonView,
)
    requires
        enumeration.to_set() == values,
        canon_sorted(enumeration.map_values(key)),
    ensures
        sort_canon(values.map(key)) == enumeration.map_values(key),
        enumeration.len() == values.len(),
{
    let image = enumeration.map_values(key);
    enumeration.lemma_to_set_map_commutes(key);
    lemma_sort_canon_eq(values.map(key), image);
    lemma_canon_sorted_no_duplicates(image);
    assert(enumeration.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < enumeration.len() && 0 <= j < enumeration.len()
                && i != j implies enumeration[i] != enumeration[j] by {
            assert(image[i] == key(enumeration[i]));
            assert(image[j] == key(enumeration[j]));
        }
    }
    enumeration.unique_seq_to_set();
}

pub proof fn lemma_canon_set_definition(values: Set<ValueView>)
    ensures
        canon(ValueView::Set(values)) == CanonView::Set(sort_canon(values.map(
            |value: ValueView| if values.contains(value) { canon(value) } else { CanonView::Null },
        ))),
{
    reveal(canon);
    broadcast use lemma_sort_canon;
    let key = |value: ValueView| if values.contains(value) { canon(value) } else { CanonView::Null };
    let sequence = canon(ValueView::Set(values))->Set_0;
    assert(sequence.to_set() =~= values.map(key));
    assert(canon_sorted(sequence));
    lemma_sort_canon_eq(values.map(key), sequence);
}

pub proof fn lemma_canon_object_definition(values: Set<(ValueView, ValueView)>)
    ensures
        canon(ValueView::Object(values)) == CanonView::Object(sort_canon(values.map(
            |entry: (ValueView, ValueView)| if values.contains(entry) {
                canon_entry(entry.0, entry.1)
            } else {
                CanonView::Null
            },
        ))),
{
    reveal(canon);
    broadcast use lemma_sort_canon;
    let key = |entry: (ValueView, ValueView)| if values.contains(entry) {
        canon_entry(entry.0, entry.1)
    } else {
        CanonView::Null
    };
    let sequence = canon(ValueView::Object(values))->Object_0;
    assert(sequence.to_set() =~= values.map(key));
    assert(canon_sorted(sequence));
    lemma_sort_canon_eq(values.map(key), sequence);
}

pub proof fn lemma_canon_set(values: Set<ValueView>, enumeration: Seq<&Value>)
    requires
        enumeration.map_values(|value: &Value| value@).to_set() == values,
        canon_sorted(canon_values(enumeration)),
    ensures
        canon(ValueView::Set(values)) == CanonView::Set(canon_values(enumeration)),
        enumeration.len() == values.len(),
{
    reveal(canon_values);
    lemma_canon_set_definition(values);
    let views = enumeration.map_values(|value: &Value| value@);
    let key = |value: ValueView| if values.contains(value) {
        canon(value)
    } else {
        CanonView::Null
    };
    assert(views.map_values(key) =~= canon_values(enumeration)) by {
        assert forall|i: int| 0 <= i < views.len() implies
            #[trigger] views.map_values(key)[i] == canon_values(enumeration)[i] by {
            assert(views.to_set().contains(views[i]));
        }
    }
    lemma_sorted_image(values, views, key);
    assert(canon(ValueView::Set(values))
        == CanonView::Set(sort_canon(values.map(key))));
}

pub proof fn lemma_canon_object(
    values: Set<(ValueView, ValueView)>,
    enumeration: Seq<(&Value, &Value)>,
)
    requires
        enumeration.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@)).to_set()
            == values,
        canon_sorted(canon_entries(enumeration)),
    ensures
        canon(ValueView::Object(values)) == CanonView::Object(canon_entries(enumeration)),
        enumeration.len() == values.len(),
{
    reveal(canon_entries);
    lemma_canon_object_definition(values);
    let views = enumeration.map_values(|entry: (&Value, &Value)| (entry.0@, entry.1@));
    let key = |entry: (ValueView, ValueView)| if values.contains(entry) {
        canon_entry(entry.0, entry.1)
    } else {
        CanonView::Null
    };
    assert(views.map_values(key) =~= canon_entries(enumeration)) by {
        assert forall|i: int| 0 <= i < views.len() implies
            #[trigger] views.map_values(key)[i] == canon_entries(enumeration)[i] by {
            assert(views.to_set().contains(views[i]));
        }
    }
    lemma_sorted_image(values, views, key);
    assert(canon(ValueView::Object(values))
        == CanonView::Object(sort_canon(values.map(key))));
}

pub proof fn lemma_canon_set_len(values: Set<ValueView>)
    requires
        values.injective_on(|value: ValueView| canon(value)),
    ensures
        (canon(ValueView::Set(values))->Set_0).len() == values.len(),
{
    lemma_canon_set_definition(values);
    let key = |value: ValueView| if values.contains(value) {
        canon(value)
    } else {
        CanonView::Null
    };
    assert(values.injective_on(key)) by {
        assert forall|a: ValueView, b: ValueView|
            values.contains(a) && values.contains(b)
                && #[trigger] key(a) == #[trigger] key(b) implies a == b by {
            assert(canon(a) == canon(b));
            lemma_injective_apply(values, |value: ValueView| canon(value), a, b);
        }
    }
    vstd::set_lib::lemma_map_size(values, values.map(key), key);
    lemma_sort_canon(values.map(key));
    assert(canon(ValueView::Set(values))
        == CanonView::Set(sort_canon(values.map(key))));
}

pub proof fn lemma_canon_object_len(values: Set<(ValueView, ValueView)>)
    requires
        values.injective_on(|entry: (ValueView, ValueView)| canon_entry(entry.0, entry.1)),
    ensures
        (canon(ValueView::Object(values))->Object_0).len() == values.len(),
{
    lemma_canon_object_definition(values);
    let key = |entry: (ValueView, ValueView)| if values.contains(entry) {
        canon_entry(entry.0, entry.1)
    } else {
        CanonView::Null
    };
    assert(values.injective_on(key)) by {
        assert forall|a: (ValueView, ValueView), b: (ValueView, ValueView)|
            values.contains(a) && values.contains(b)
                && #[trigger] key(a) == #[trigger] key(b) implies a == b by {
            assert(canon_entry(a.0, a.1) == canon_entry(b.0, b.1));
            lemma_injective_apply(
                values, |entry: (ValueView, ValueView)| canon_entry(entry.0, entry.1), a, b,
            );
        }
    }
    vstd::set_lib::lemma_map_size(values, values.map(key), key);
    lemma_sort_canon(values.map(key));
    assert(canon(ValueView::Object(values))
        == CanonView::Object(sort_canon(values.map(key))));
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Value {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Value) -> bool {
        value_cmp(self@, other@) == Ordering::Equal
    }
}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for Value {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Value) -> Option<Ordering> {
        Some(value_cmp(self@, other@))
    }
}

impl vstd::std_specs::cmp::OrdSpecImpl for Value {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Value) -> Ordering {
        value_cmp(self@, other@)
    }
}

pub proof fn lemma_value_obeys_cmp()
    ensures
        vstd::laws_cmp::obeys_cmp::<Value>(),
{
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    assert forall|x: Value, y: Value| #[trigger] x.eq_spec(&y) <==> y.eq_spec(&x) by {
        lemma_canon_cmp_antisym(canon(x@), canon(y@));
    }
    assert forall|x: Value, y: Value, z: Value|
        x.eq_spec(&y) && #[trigger] y.eq_spec(&z) implies #[trigger] x.eq_spec(&z) by {
        lemma_canon_cmp_equal(canon(x@), canon(y@));
        lemma_canon_cmp_equal(canon(y@), canon(z@));
        lemma_canon_cmp_refl(canon(x@));
    }
    assert forall|x: Value, y: Value| #[trigger]
        x.partial_cmp_spec(&y) == Some(Ordering::Less) <==> y.partial_cmp_spec(&x) == Some(
            Ordering::Greater,
        ) by {
        lemma_canon_cmp_antisym(canon(x@), canon(y@));
    }
    assert forall|x: Value, y: Value, z: Value|
        x.partial_cmp_spec(&y) == Some(Ordering::Less) && #[trigger] y.partial_cmp_spec(&z) == Some(
            Ordering::Less,
        ) implies #[trigger] x.partial_cmp_spec(&z) == Some(Ordering::Less) by {
        lemma_canon_cmp_trans(canon(x@), canon(y@), canon(z@));
    }
    assert forall|x: Value, y: Value, z: Value|
        x.partial_cmp_spec(&y) == Some(Ordering::Greater) && #[trigger] y.partial_cmp_spec(&z)
            == Some(Ordering::Greater) implies #[trigger] x.partial_cmp_spec(&z) == Some(
            Ordering::Greater,
        ) by {
        lemma_canon_cmp_antisym(canon(x@), canon(y@));
        lemma_canon_cmp_antisym(canon(y@), canon(z@));
        lemma_canon_cmp_antisym(canon(x@), canon(z@));
        lemma_canon_cmp_trans(canon(z@), canon(y@), canon(x@));
    }
}

// What vstd's `BTreeSet`/`BTreeMap` specs need to know about `Value` keys, stated without
// `Value: Ord`. Verus rejects proofs reachable from `compare_values` that use `Value: Ord`,
// since `Value`'s `Ord` impl calls `compare_values` and `decreases` can't break a cycle
// through a trait impl. So `Set` and `Object` carry these facts in their type invariants.
// They hold unconditionally (`lemma_value_btree_key_laws`), so this adds no trust.
pub open spec fn value_btree_key_laws() -> bool {
    &&& vstd::std_specs::btree::key_obeys_cmp_spec::<Value>()
    &&& forall|keys: Seq<Value>|
        #[trigger] vstd::std_specs::btree::increasing_seq(keys) ==> forall|i: int, j: int|
            #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() ==> value_cmp(keys[i]@, keys[j]@) == Ordering::Less
    &&& forall|keys: Seq<&Value>|
        #[trigger] vstd::std_specs::btree::increasing_seq(keys) ==> forall|i: int, j: int|
            #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() ==> value_cmp(keys[i]@, keys[j]@) == Ordering::Less
}

pub proof fn lemma_value_btree_key_laws()
    ensures
        value_btree_key_laws(),
{
    lemma_value_obeys_cmp();
    broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    assert(vstd::laws_cmp::obeys_cmp::<&Value>());
    assert forall|keys: Seq<Value>| #[trigger] vstd::std_specs::btree::increasing_seq(keys) implies
        forall|i: int, j: int| #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() ==> value_cmp(keys[i]@, keys[j]@) == Ordering::Less by {
        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
        assert forall|i: int, j: int| #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() implies value_cmp(keys[i]@, keys[j]@) == Ordering::Less by {
            assert(keys[i].cmp_spec(&keys[j]) == Ordering::Less);
        }
    }
    assert forall|keys: Seq<&Value>| #[trigger] vstd::std_specs::btree::increasing_seq(keys) implies
        forall|i: int, j: int| #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() ==> value_cmp(keys[i]@, keys[j]@) == Ordering::Less by {
        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
        assert forall|i: int, j: int| #![trigger keys[i], keys[j]]
            0 <= i < j < keys.len() implies value_cmp(keys[i]@, keys[j]@) == Ordering::Less by {
            assert(<&Value as OrdSpec>::cmp_spec(&keys[i], &keys[j]) == Ordering::Less);
        }
    }
}

} // verus!

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

verus! {

use core::cmp::Ordering;
use vstd::std_specs::cmp::OrdSpec;

pub(crate) enum ComparisonFrame {
    Value(CanonView, CanonView),
    Sequence(Seq<CanonView>, Seq<CanonView>),
}

#[verifier::opaque]
spec fn frame_model(frame: CompareFrame<'_>) -> ComparisonFrame {
    match frame {
        CompareFrame::Value(a, b) => ComparisonFrame::Value(canon(a@), canon(b@)),
        CompareFrame::Array(a, b) => ComparisonFrame::Sequence(
            canon_values(a.remaining()), canon_values(b.remaining()),
        ),
        CompareFrame::Set(a, b) => ComparisonFrame::Sequence(
            canon_values(a.remaining()), canon_values(b.remaining()),
        ),
        CompareFrame::Object(a, b) => ComparisonFrame::Sequence(
            canon_entries(a.remaining()), canon_entries(b.remaining()),
        ),
    }
}

proof fn lemma_frame_model(frame: CompareFrame<'_>)
    ensures
        frame_model(frame) == match frame {
            CompareFrame::Value(a, b) => ComparisonFrame::Value(canon(a@), canon(b@)),
            CompareFrame::Array(a, b) => ComparisonFrame::Sequence(
                canon_values(a.remaining()), canon_values(b.remaining()),
            ),
            CompareFrame::Set(a, b) => ComparisonFrame::Sequence(
                canon_values(a.remaining()), canon_values(b.remaining()),
            ),
            CompareFrame::Object(a, b) => ComparisonFrame::Sequence(
                canon_entries(a.remaining()), canon_entries(b.remaining()),
            ),
        },
{
    reveal(frame_model);
}

#[verifier::opaque]
spec fn frame_order(frame: ComparisonFrame) -> Ordering {
    match frame {
        ComparisonFrame::Value(a, b) => canon_cmp(a, b),
        ComparisonFrame::Sequence(a, b) => canon_seq_cmp(a, b),
    }
}

spec fn frame_same(frame: ComparisonFrame) -> bool {
    match frame {
        ComparisonFrame::Value(a, b) => a == b,
        ComparisonFrame::Sequence(a, b) => a == b,
    }
}

// The order `bool::cmp` produces.
spec fn bool_order(x: bool, y: bool) -> Ordering {
    if x == y {
        Ordering::Equal
    } else if x {
        Ordering::Greater
    } else {
        Ordering::Less
    }
}

// What comparing two values decides before descending into containers.
spec fn value_frame_order(a: ValueView, b: ValueView, frame: ComparisonFrame) -> bool {
    match (a, b) {
        (ValueView::Null, ValueView::Null)
        | (ValueView::Undefined, ValueView::Undefined) =>
            frame_order(frame) == Ordering::Equal,
        (ValueView::Bool(x), ValueView::Bool(y)) => frame_order(frame) == bool_order(x, y),
        (ValueView::Number(x), ValueView::Number(y)) =>
            frame_order(frame) == x.cmp_values(y),
        (ValueView::String(x), ValueView::String(y)) =>
            frame_order(frame) == bytes_cmp(vstd::utf8::encode_utf8(x), vstd::utf8::encode_utf8(y))
                && frame_same(frame)
                    == (vstd::utf8::encode_utf8(x) == vstd::utf8::encode_utf8(y)),
        (ValueView::Array(x), ValueView::Array(y)) => frame_same(frame) ==> x.len() == y.len(),
        (ValueView::Set(_), ValueView::Set(_))
        | (ValueView::Object(_), ValueView::Object(_)) => true,
        _ => frame_order(frame) == cmp_int(a.rank() as int, b.rank() as int),
    }
}

proof fn lemma_value_frame(a: ValueView, b: ValueView)
    ensures
        value_frame_order(a, b, ComparisonFrame::Value(canon(a), canon(b))),
{
    reveal(frame_order);
    lemma_canon_shape(a);
    lemma_canon_shape(b);
    match (a, b) {
        (ValueView::Number(x), ValueView::Number(y)) => lemma_number_cmp(x, y),
        _ => {
            if a.rank() != b.rank() {
                lemma_value_cmp_ranks(a, b);
            }
        },
    }
}

// An iterator pair with an exhausted side compares by which side still has elements.
spec fn exhausted_order(left: nat, right: nat, frame: ComparisonFrame) -> bool {
    left == 0 || right == 0 ==> frame_order(frame) == cmp_int(left as int, right as int)
}

// Facts about a popped frame that the arms of the comparison loop rely on.
proof fn lemma_popped_frame(frame: CompareFrame<'_>)
    ensures
        (frame_order(frame_model(frame)) == Ordering::Equal) == frame_same(frame_model(frame)),
        match frame {
            CompareFrame::Value(a, b) =>
                frame_model(frame) == ComparisonFrame::Value(canon(a@), canon(b@))
                    && value_frame_order(a@, b@, frame_model(frame)),
            CompareFrame::Array(a, b) =>
                exhausted_order(a.remaining().len(), b.remaining().len(), frame_model(frame)),
            CompareFrame::Set(a, b) =>
                exhausted_order(a.remaining().len(), b.remaining().len(), frame_model(frame)),
            CompareFrame::Object(a, b) =>
                exhausted_order(a.remaining().len(), b.remaining().len(), frame_model(frame)),
        },
{
    lemma_frame_model(frame);
    lemma_frame_facts(frame_model(frame));
    match frame {
        CompareFrame::Value(a, b) => lemma_value_frame(a@, b@),
        CompareFrame::Array(a, b) => {
            reveal(frame_order);
            lemma_canon_values(a.remaining());
            lemma_canon_values(b.remaining());
        },
        CompareFrame::Set(a, b) => {
            reveal(frame_order);
            lemma_canon_values(a.remaining());
            lemma_canon_values(b.remaining());
        },
        CompareFrame::Object(a, b) => {
            reveal(frame_order);
            lemma_canon_entries(a.remaining());
            lemma_canon_entries(b.remaining());
        },
    }
}

pub(crate) open spec fn comparison_result(
    expected: Ordering, actual: Ordering, equality: Option<bool>,
) -> bool {
    if equality == Some(true) {
        (actual == Ordering::Equal) == (expected == Ordering::Equal)
    } else {
        actual == expected
    }
}

// Both predicates quantify over every closure state: Verus does not model a call through
// `&mut impl FnMut` as changing the closure, but at runtime the state may change between calls.
#[verifier::prophetic]
pub(crate) open spec fn checkpoint_callable<E, F: FnMut() -> core::result::Result<(), E>>(
    callback: F,
) -> bool {
    forall|state: F| #[trigger] call_requires(state, ())
}

#[verifier::prophetic]
pub(crate) open spec fn checkpoint_infallible<E, F: FnMut() -> core::result::Result<(), E>>(
    callback: F,
) -> bool {
    forall|state: F, result: core::result::Result<(), E>|
        #[trigger] call_ensures(state, (), result) ==> result is Ok
}

spec fn canon_size(value: CanonView) -> nat
    decreases value,
{
    match value {
        CanonView::Array(values) | CanonView::Set(values) | CanonView::Object(values) =>
            2 + canon_sequence_size(values) + values.len(),
        _ => 1,
    }
}

spec fn canon_sequence_size(values: Seq<CanonView>) -> nat
    decreases values,
{
    if values.len() == 0 {
        0
    } else {
        canon_size(values[0]) + canon_sequence_size(values.drop_first())
    }
}

#[verifier::opaque]
spec fn frame_size(frame: ComparisonFrame) -> nat {
    match frame {
        ComparisonFrame::Value(a, b) => canon_size(a) + canon_size(b),
        ComparisonFrame::Sequence(a, b) =>
            1 + canon_sequence_size(a) + canon_sequence_size(b) + a.len() + b.len(),
    }
}

#[verifier::opaque]
spec fn stack_order(frames: Seq<ComparisonFrame>) -> Ordering
    decreases frames.len(),
{
    if frames.len() == 0 {
        Ordering::Equal
    } else if frame_order(frames.last()) == Ordering::Equal {
        stack_order(frames.drop_last())
    } else {
        frame_order(frames.last())
    }
}

#[verifier::opaque]
spec fn stack_size(frames: Seq<ComparisonFrame>) -> nat
    decreases frames.len(),
{
    if frames.len() == 0 {
        0
    } else {
        stack_size(frames.drop_last()) + frame_size(frames.last())
    }
}

#[verifier::opaque]
spec fn pending_model(pending: Seq<CompareFrame<'_>>) -> Seq<ComparisonFrame> {
    pending.map_values(|frame: CompareFrame<'_>| frame_model(frame))
}

proof fn lemma_pending_model(pending: Seq<CompareFrame<'_>>)
    ensures
        pending_model(pending).len() == pending.len(),
        pending.len() == 0 ==> pending_model(pending) == Seq::<ComparisonFrame>::empty(),
{
    reveal(pending_model);
    if pending.len() == 0 {
        assert(pending_model(pending) =~= Seq::<ComparisonFrame>::empty());
    }
}

proof fn lemma_pending_push<'a>(pending: Seq<CompareFrame<'a>>, frame: CompareFrame<'a>)
    ensures
        pending_model(pending.push(frame)) == pending_model(pending).push(frame_model(frame)),
{
    reveal(pending_model);
    assert(pending_model(pending.push(frame))
        =~= pending_model(pending).push(frame_model(frame)));
}

proof fn lemma_pending_pop(pending: Seq<CompareFrame<'_>>)
    requires
        pending.len() > 0,
    ensures
        pending_model(pending.subrange(0, pending.len() - 1))
            .push(frame_model(pending.last())) == pending_model(pending),
{
    reveal(pending_model);
    assert(pending_model(pending.subrange(0, pending.len() - 1))
        .push(frame_model(pending.last())) =~= pending_model(pending));
}

spec fn comparison_stack(
    pending: Seq<CompareFrame<'_>>,
    current: Option<CompareFrame<'_>>,
) -> Seq<ComparisonFrame> {
    match current {
        Some(frame) => pending_model(pending).push(frame_model(frame)),
        None => pending_model(pending),
    }
}

proof fn lemma_stack_empty(frames: Seq<ComparisonFrame>)
    requires
        frames.len() == 0,
    ensures
        stack_order(frames) == Ordering::Equal,
        stack_size(frames) == 0,
{
    reveal(stack_order);
    reveal(stack_size);
}

proof fn lemma_frame_facts(frame: ComparisonFrame)
    ensures
        frame_size(frame) > 0,
        (frame_order(frame) == Ordering::Equal) == frame_same(frame),
{
    reveal(frame_size);
    reveal(frame_order);
    match frame {
        ComparisonFrame::Value(a, b) => {
            if canon_cmp(a, b) == Ordering::Equal {
                lemma_canon_cmp_equal(a, b);
            }
            if a == b {
                lemma_canon_cmp_refl(a);
            }
        },
        ComparisonFrame::Sequence(a, b) => {
            if canon_seq_cmp(a, b) == Ordering::Equal {
                lemma_canon_seq_cmp_equal(a, b);
            }
            if a == b {
                lemma_canon_seq_cmp_refl(a);
            }
        },
    }
}

proof fn lemma_stack_push(prefix: Seq<ComparisonFrame>, frame: ComparisonFrame)
    ensures
        stack_order(prefix.push(frame)) == if frame_order(frame) == Ordering::Equal {
            stack_order(prefix)
        } else {
            frame_order(frame)
        },
        stack_size(prefix.push(frame)) == stack_size(prefix) + frame_size(frame),
{
    reveal(stack_order);
    reveal(stack_size);
    assert(prefix.push(frame).drop_last() =~= prefix);
}

proof fn lemma_stack_concat(prefix: Seq<ComparisonFrame>, suffix: Seq<ComparisonFrame>)
    ensures
        stack_order(prefix + suffix) == if stack_order(suffix) == Ordering::Equal {
            stack_order(prefix)
        } else {
            stack_order(suffix)
        },
        stack_size(prefix + suffix) == stack_size(prefix) + stack_size(suffix),
    decreases suffix.len(),
{
    reveal(stack_order);
    reveal(stack_size);
    if suffix.len() == 0 {
        assert(prefix + suffix =~= prefix);
    } else {
        assert((prefix + suffix).drop_last() =~= prefix + suffix.drop_last());
        lemma_stack_concat(prefix, suffix.drop_last());
    }
}

proof fn lemma_stack_replace(
    prefix: Seq<ComparisonFrame>,
    before: ComparisonFrame,
    after: Seq<ComparisonFrame>,
)
    requires
        stack_order(after) == frame_order(before),
        stack_size(after) < frame_size(before),
    ensures
        stack_order(prefix + after) == stack_order(prefix.push(before)),
        stack_size(prefix + after) < stack_size(prefix.push(before)),
{
    lemma_stack_concat(prefix, after);
    lemma_stack_push(prefix, before);
}

proof fn lemma_stack_atomic(
    prefix: Seq<ComparisonFrame>,
    frame: ComparisonFrame,
    order: Ordering,
    equality: Option<bool>,
)
    requires
        comparison_result(frame_order(frame), order, equality),
    ensures
        order == Ordering::Equal ==> stack_order(prefix) == stack_order(prefix.push(frame)),
        order != Ordering::Equal ==>
            comparison_result(stack_order(prefix.push(frame)), order, equality),
        stack_size(prefix) < stack_size(prefix.push(frame)),
{
    lemma_frame_facts(frame);
    lemma_stack_push(prefix, frame);
}

// One loop iteration turned the stack `before` into `pending` and produced `order`. An equal
// order keeps the stack's order while shrinking it; any other order decides the comparison.
// Opaque so the loop's arms meet at a single congruent fact.
#[verifier::opaque]
spec fn step_ok(
    before: Seq<ComparisonFrame>,
    pending: Seq<CompareFrame<'_>>,
    order: Ordering,
    equality: Option<bool>,
) -> bool {
    if order == Ordering::Equal {
        stack_order(pending_model(pending)) == stack_order(before)
            && stack_size(pending_model(pending)) < stack_size(before)
    } else {
        comparison_result(stack_order(before), order, equality)
    }
}

proof fn lemma_step(
    before: Seq<ComparisonFrame>,
    pending: Seq<CompareFrame<'_>>,
    order: Ordering,
    equality: Option<bool>,
)
    requires
        step_ok(before, pending, order, equality),
    ensures
        order == Ordering::Equal ==> stack_order(pending_model(pending)) == stack_order(before)
            && stack_size(pending_model(pending)) < stack_size(before),
        order != Ordering::Equal ==> comparison_result(stack_order(before), order, equality),
{
    reveal(step_ok);
}

// Deciding the top frame without pushing new frames.
proof fn lemma_atomic_step(
    pending: Seq<CompareFrame<'_>>,
    frame: ComparisonFrame,
    order: Ordering,
    equality: Option<bool>,
)
    requires
        comparison_result(frame_order(frame), order, equality),
    ensures
        step_ok(pending_model(pending).push(frame), pending, order, equality),
{
    reveal(step_ok);
    lemma_stack_atomic(pending_model(pending), frame, order, equality);
}

// The steps of the loop arms that decide a popped frame without a block of their own.
proof fn lemma_popped_steps<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    equality: Option<bool>,
)
    ensures
        ({
            let before = pending_model(rest).push(frame_model(frame));
            match frame {
                CompareFrame::Value(a, b) => match (*a, *b) {
                    (Value::Null, Value::Null) | (Value::Undefined, Value::Undefined) =>
                        step_ok(before, rest, Ordering::Equal, equality),
                    (Value::Bool(x), Value::Bool(y)) =>
                        step_ok(before, rest, bool_order(x, y), equality),
                    (Value::Number(x), Value::Number(y)) =>
                        step_ok(before, rest, x@.cmp_values(y@), equality),
                    (Value::String(_), Value::String(_))
                    | (Value::Array(_), Value::Array(_))
                    | (Value::Set(_), Value::Set(_))
                    | (Value::Object(_), Value::Object(_)) => true,
                    _ => step_ok(before, rest, a@.rank().cmp_spec(&b@.rank()), equality),
                },
                CompareFrame::Array(a, b) =>
                    a.remaining().len() == 0 || b.remaining().len() == 0 ==> step_ok(
                        before,
                        rest,
                        bool_order(a.remaining().len() > 0, b.remaining().len() > 0),
                        equality,
                    ),
                CompareFrame::Set(a, b) =>
                    a.remaining().len() == 0 || b.remaining().len() == 0 ==> step_ok(
                        before,
                        rest,
                        bool_order(a.remaining().len() > 0, b.remaining().len() > 0),
                        equality,
                    ),
                CompareFrame::Object(a, b) =>
                    a.remaining().len() == 0 || b.remaining().len() == 0 ==> step_ok(
                        before,
                        rest,
                        bool_order(a.remaining().len() > 0, b.remaining().len() > 0),
                        equality,
                    ),
            }
        }),
{
    let this = frame_model(frame);
    lemma_popped_frame(frame);
    match frame {
        CompareFrame::Value(a, b) => match (*a, *b) {
            (Value::Null, Value::Null) | (Value::Undefined, Value::Undefined) =>
                lemma_atomic_step(rest, this, Ordering::Equal, equality),
            (Value::Bool(x), Value::Bool(y)) =>
                lemma_atomic_step(rest, this, bool_order(x, y), equality),
            (Value::Number(x), Value::Number(y)) =>
                lemma_atomic_step(rest, this, x@.cmp_values(y@), equality),
            (Value::String(_), Value::String(_))
            | (Value::Array(_), Value::Array(_))
            | (Value::Set(_), Value::Set(_))
            | (Value::Object(_), Value::Object(_)) => {},
            _ => lemma_atomic_step(rest, this, a@.rank().cmp_spec(&b@.rank()), equality),
        },
        CompareFrame::Array(a, b) => {
            let order = bool_order(a.remaining().len() > 0, b.remaining().len() > 0);
            if a.remaining().len() == 0 || b.remaining().len() == 0 {
                lemma_atomic_step(rest, this, order, equality);
            }
        },
        CompareFrame::Set(a, b) => {
            let order = bool_order(a.remaining().len() > 0, b.remaining().len() > 0);
            if a.remaining().len() == 0 || b.remaining().len() == 0 {
                lemma_atomic_step(rest, this, order, equality);
            }
        },
        CompareFrame::Object(a, b) => {
            let order = bool_order(a.remaining().len() > 0, b.remaining().len() > 0);
            if a.remaining().len() == 0 || b.remaining().len() == 0 {
                lemma_atomic_step(rest, this, order, equality);
            }
        },
    }
}

proof fn lemma_expand_container(
    prefix: Seq<ComparisonFrame>, before: ComparisonFrame, after: ComparisonFrame,
)
    requires
        match (before, after) {
            (ComparisonFrame::Value(CanonView::Array(a), CanonView::Array(b)),
                ComparisonFrame::Sequence(x, y))
            | (ComparisonFrame::Value(CanonView::Set(a), CanonView::Set(b)),
                ComparisonFrame::Sequence(x, y))
            | (ComparisonFrame::Value(CanonView::Object(a), CanonView::Object(b)),
                ComparisonFrame::Sequence(x, y)) => a == x && b == y,
            _ => false,
        },
    ensures
        stack_order(prefix.push(after)) == stack_order(prefix.push(before)),
        stack_size(prefix.push(after)) < stack_size(prefix.push(before)),
{
    reveal(frame_size);
    reveal(frame_order);
    lemma_stack_empty(Seq::empty());
    lemma_stack_push(Seq::empty(), after);
    lemma_stack_replace(prefix, before, seq![after]);
    assert(prefix + seq![after] =~= prefix.push(after));
}

proof fn lemma_expand_sequence(prefix: Seq<ComparisonFrame>, a: Seq<CanonView>, b: Seq<CanonView>)
    requires
        a.len() > 0,
        b.len() > 0,
    ensures
        stack_order(prefix.push(ComparisonFrame::Sequence(a.drop_first(), b.drop_first()))
            .push(ComparisonFrame::Value(a[0], b[0])))
            == stack_order(prefix.push(ComparisonFrame::Sequence(a, b))),
        stack_size(prefix.push(ComparisonFrame::Sequence(a.drop_first(), b.drop_first()))
            .push(ComparisonFrame::Value(a[0], b[0])))
            < stack_size(prefix.push(ComparisonFrame::Sequence(a, b))),
{
    reveal(frame_size);
    reveal(frame_order);
    lemma_stack_empty(Seq::empty());
    let tail = ComparisonFrame::Sequence(a.drop_first(), b.drop_first());
    let head = ComparisonFrame::Value(a[0], b[0]);
    let after = seq![tail, head];
    assert(after =~= Seq::<ComparisonFrame>::empty().push(tail).push(head));
    lemma_stack_push(Seq::empty(), tail);
    lemma_stack_push(seq![tail], head);
    lemma_stack_replace(prefix, ComparisonFrame::Sequence(a, b), after);
    assert(prefix + after =~= prefix.push(tail).push(head));
}

proof fn lemma_entry_size(key: CanonView, value: CanonView)
    ensures
        canon_size(CanonView::Array(seq![key, value])) == 4 + canon_size(key) + canon_size(value),
{
    reveal_with_fuel(canon_size, 3);
    reveal_with_fuel(canon_sequence_size, 3);
    assert(seq![key, value].drop_first() =~= seq![value]);
    assert(seq![value].drop_first() =~= Seq::<CanonView>::empty());
}

proof fn lemma_expand_object(
    prefix: Seq<ComparisonFrame>, a: Seq<CanonView>, b: Seq<CanonView>,
    ak: CanonView, av: CanonView, bk: CanonView, bv: CanonView,
)
    requires
        a.len() > 0,
        b.len() > 0,
        a[0] == CanonView::Array(seq![ak, av]),
        b[0] == CanonView::Array(seq![bk, bv]),
    ensures
        stack_order(prefix.push(ComparisonFrame::Sequence(a.drop_first(), b.drop_first()))
            .push(ComparisonFrame::Value(av, bv)).push(ComparisonFrame::Value(ak, bk)))
            == stack_order(prefix.push(ComparisonFrame::Sequence(a, b))),
        stack_size(prefix.push(ComparisonFrame::Sequence(a.drop_first(), b.drop_first()))
            .push(ComparisonFrame::Value(av, bv)).push(ComparisonFrame::Value(ak, bk)))
            < stack_size(prefix.push(ComparisonFrame::Sequence(a, b))),
{
    reveal(frame_size);
    reveal(frame_order);
    lemma_stack_empty(Seq::empty());
    lemma_entry_size(ak, av);
    lemma_entry_size(bk, bv);
    lemma_canon_entry_cmp(ak, av, bk, bv);
    let tail = ComparisonFrame::Sequence(a.drop_first(), b.drop_first());
    let value = ComparisonFrame::Value(av, bv);
    let key = ComparisonFrame::Value(ak, bk);
    let after = seq![tail, value, key];
    assert(after =~= Seq::<ComparisonFrame>::empty().push(tail).push(value).push(key));
    assert(seq![tail, value] =~= Seq::<ComparisonFrame>::empty().push(tail).push(value));
    lemma_stack_push(Seq::empty(), tail);
    lemma_stack_push(seq![tail], value);
    lemma_stack_push(seq![tail, value], key);
    assert(stack_size(after) == frame_size(tail) + frame_size(value) + frame_size(key));
    assert(canon_sequence_size(a) == canon_size(a[0]) + canon_sequence_size(a.drop_first()));
    assert(canon_sequence_size(b) == canon_size(b[0]) + canon_sequence_size(b.drop_first()));
    lemma_stack_replace(prefix, ComparisonFrame::Sequence(a, b), after);
    assert(prefix + after =~= prefix.push(tail).push(value).push(key));
}

// Pushing the iterators of two containers in place of the popped container frame.
proof fn lemma_expand_value<'a>(
    rest: Seq<CompareFrame<'a>>,
    before: ComparisonFrame,
    pending: Seq<CompareFrame<'a>>,
    equality: Option<bool>,
)
    requires
        pending == rest.push(pending.last()),
        match (before, pending.last()) {
            (
                ComparisonFrame::Value(CanonView::Array(x), CanonView::Array(y)),
                CompareFrame::Array(a, b),
            ) => x == canon_values(a.remaining()) && y == canon_values(b.remaining()),
            (
                ComparisonFrame::Value(CanonView::Set(x), CanonView::Set(y)),
                CompareFrame::Set(a, b),
            ) => x == canon_values(a.remaining()) && y == canon_values(b.remaining()),
            (
                ComparisonFrame::Value(CanonView::Object(x), CanonView::Object(y)),
                CompareFrame::Object(a, b),
            ) => x == canon_entries(a.remaining()) && y == canon_entries(b.remaining()),
            _ => false,
        },
    ensures
        step_ok(pending_model(rest).push(before), pending, Ordering::Equal, equality),
{
    reveal(step_ok);
    let frame = pending.last();
    lemma_frame_model(frame);
    lemma_pending_push(rest, frame);
    lemma_expand_container(pending_model(rest), before, frame_model(frame));
}

// Each lemma below packages one step of the comparison loop: its requires restate facts that the
// executable code establishes, and its ensures give only the resulting `step_ok` or early-return
// fact. Keeping the model reasoning inside these lemmas keeps the loop's own query small.

// Two identical values decide their frame as equal.
proof fn lemma_same_step<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    equality: Option<bool>,
)
    requires
        frame matches CompareFrame::Value(a, b) && a == b,
    ensures
        step_ok(pending_model(rest).push(frame_model(frame)), rest, Ordering::Equal, equality),
{
    lemma_popped_frame(frame);
    lemma_atomic_step(rest, frame_model(frame), Ordering::Equal, equality);
}

// Strings or containers of different lengths are unequal.
proof fn lemma_differ_step<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    equality: Option<bool>,
)
    requires
        equality == Some(true),
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y) {
                (Value::String(a), Value::String(b)) =>
                    a.spec_bytes().len() as usize != b.spec_bytes().len() as usize,
                (Value::Array(a), Value::Array(b)) => a@.len() != b@.len(),
                (Value::Set(a), Value::Set(b)) =>
                    (canon(ValueView::Set(a@))->Set_0).len()
                        != (canon(ValueView::Set(b@))->Set_0).len(),
                (Value::Object(a), Value::Object(b)) =>
                    (canon(ValueView::Object(a@))->Object_0).len()
                        != (canon(ValueView::Object(b@))->Object_0).len(),
                _ => false,
            },
            _ => false,
        },
    ensures
        comparison_result(
            stack_order(pending_model(rest).push(frame_model(frame))),
            Ordering::Less,
            equality,
        ),
{
    lemma_popped_frame(frame);
    if let CompareFrame::Value(x, y) = frame {
        lemma_canon_shape(x@);
        lemma_canon_shape(y@);
    }
    lemma_stack_atomic(pending_model(rest), frame_model(frame), Ordering::Less, equality);
}

// Pushing the iterators of two containers in place of their frame.
proof fn lemma_expand_step<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    pending: Seq<CompareFrame<'a>>,
    equality: Option<bool>,
)
    requires
        pending == rest.push(pending.last()),
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y, pending.last()) {
                (Value::Array(x), Value::Array(y), CompareFrame::Array(a, b)) =>
                    canon(ValueView::Array(x@)) == CanonView::Array(canon_values(a.remaining()))
                        && canon(ValueView::Array(y@))
                            == CanonView::Array(canon_values(b.remaining())),
                (Value::Set(x), Value::Set(y), CompareFrame::Set(a, b)) =>
                    canon(ValueView::Set(x@)) == CanonView::Set(canon_values(a.remaining()))
                        && canon(ValueView::Set(y@)) == CanonView::Set(canon_values(b.remaining())),
                (Value::Object(x), Value::Object(y), CompareFrame::Object(a, b)) =>
                    canon(ValueView::Object(x@))
                        == CanonView::Object(canon_entries(a.remaining()))
                        && canon(ValueView::Object(y@))
                            == CanonView::Object(canon_entries(b.remaining())),
                _ => false,
            },
            _ => false,
        },
    ensures
        step_ok(pending_model(rest).push(frame_model(frame)), pending, Ordering::Equal, equality),
{
    lemma_frame_model(frame);
    lemma_expand_value(rest, frame_model(frame), pending, equality);
}

// Comparing two strings directly decides their frame.
proof fn lemma_string_step<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    equality: Option<bool>,
)
    ensures
        <str as OrdSpec>::obeys_cmp_spec(),
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y) {
                (Value::String(a), Value::String(b)) => step_ok(
                    pending_model(rest).push(frame_model(frame)),
                    rest,
                    a.cmp_spec(&b),
                    equality,
                ),
                _ => true,
            },
            _ => true,
        },
{
    crate::verify::str_assumptions::axiom_str_cmp();
    lemma_popped_frame(frame);
    if let CompareFrame::Value(x, y) = frame {
        if let (Value::String(a), Value::String(b)) = (*x, *y) {
            lemma_atomic_step(rest, frame_model(frame), a.cmp_spec(&b), equality);
        }
    }
}

// A string frame orders like the UTF-8 bytes of its strings. Opaque so that the comparison loop
// carries it through the chunk loop without reasoning about byte comparisons.
#[verifier::opaque]
spec fn string_frame_order(frame: ComparisonFrame, a: Seq<u8>, b: Seq<u8>) -> bool {
    frame_order(frame) == bytes_cmp(a, b)
}

proof fn lemma_string_frame<'a>(frame: CompareFrame<'a>)
    ensures
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y) {
                (Value::String(a), Value::String(b)) =>
                    string_frame_order(frame_model(frame), a.spec_bytes(), b.spec_bytes()),
                _ => true,
            },
            _ => true,
        },
{
    reveal(string_frame_order);
    lemma_popped_frame(frame);
}

// Once all chunk pairs of two strings are equal, the strings compare by length.
proof fn lemma_string_tail_step<'a>(
    rest: Seq<CompareFrame<'a>>,
    frame: CompareFrame<'a>,
    equality: Option<bool>,
)
    requires
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y) {
                (Value::String(a), Value::String(b)) => {
                    let sa = a.spec_bytes();
                    let sb = b.spec_bytes();
                    &&& sa.len() <= usize::MAX
                    &&& sb.len() <= usize::MAX
                    &&& sa.take(byte_prefix_len(sa, byte_chunk_pairs(sa, sb)))
                        == sb.take(byte_prefix_len(sb, byte_chunk_pairs(sa, sb)))
                },
                _ => false,
            },
            _ => false,
        },
    ensures
        match frame {
            CompareFrame::Value(x, y) => match (*x, *y) {
                (Value::String(a), Value::String(b)) => step_ok(
                    pending_model(rest).push(frame_model(frame)),
                    rest,
                    (a.spec_bytes().len() as usize).cmp_spec(&(b.spec_bytes().len() as usize)),
                    equality,
                ),
                _ => true,
            },
            _ => true,
        },
{
    lemma_popped_frame(frame);
    if let CompareFrame::Value(x, y) = frame {
        if let (Value::String(a), Value::String(b)) = (*x, *y) {
            let sa = a.spec_bytes();
            let sb = b.spec_bytes();
            lemma_chunks_exhausted(sa, sb);
            lemma_atomic_step(
                rest,
                frame_model(frame),
                (sa.len() as usize).cmp_spec(&(sb.len() as usize)),
                equality,
            );
        }
    }
}

spec fn advanced<T>(before: Seq<T>, after: Seq<T>, item: T) -> bool {
    before.len() > 0 && item == before[0] && after == before.drop_first()
}

// Pushing the advanced iterators and their first elements in place of the popped iterators.
proof fn lemma_advance_values<'a>(
    rest: Seq<CompareFrame<'a>>,
    before: CompareFrame<'a>,
    after: CompareFrame<'a>,
    left: &'a Value,
    right: &'a Value,
    pending: Seq<CompareFrame<'a>>,
    equality: Option<bool>,
)
    requires
        pending == rest.push(after).push(CompareFrame::Value(left, right)),
        match (before, after) {
            (CompareFrame::Array(a0, b0), CompareFrame::Array(a1, b1)) =>
                advanced(a0.remaining(), a1.remaining(), left)
                    && advanced(b0.remaining(), b1.remaining(), right),
            (CompareFrame::Set(a0, b0), CompareFrame::Set(a1, b1)) =>
                advanced(a0.remaining(), a1.remaining(), left)
                    && advanced(b0.remaining(), b1.remaining(), right),
            _ => false,
        },
    ensures
        step_ok(pending_model(rest).push(frame_model(before)), pending, Ordering::Equal, equality),
{
    reveal(step_ok);
    let head = CompareFrame::Value(left, right);
    lemma_frame_model(before);
    lemma_frame_model(after);
    lemma_frame_model(head);
    lemma_pending_push(rest, after);
    lemma_pending_push(rest.push(after), head);
    let (xs, ys) = match before {
        CompareFrame::Array(a0, b0) => (a0.remaining(), b0.remaining()),
        CompareFrame::Set(a0, b0) => (a0.remaining(), b0.remaining()),
        _ => (Seq::empty(), Seq::empty()),
    };
    lemma_canon_values(xs);
    lemma_canon_values(ys);
    lemma_expand_sequence(pending_model(rest), canon_values(xs), canon_values(ys));
}

// Pushing the advanced iterators and the first keys and values in place of the popped iterators.
proof fn lemma_advance_entries<'a>(
    rest: Seq<CompareFrame<'a>>,
    before: CompareFrame<'a>,
    after: CompareFrame<'a>,
    ak: &'a Value,
    av: &'a Value,
    bk: &'a Value,
    bv: &'a Value,
    pending: Seq<CompareFrame<'a>>,
    equality: Option<bool>,
)
    requires
        pending == rest.push(after).push(CompareFrame::Value(av, bv)).push(
            CompareFrame::Value(ak, bk),
        ),
        match (before, after) {
            (CompareFrame::Object(a0, b0), CompareFrame::Object(a1, b1)) =>
                a0.remaining().len() > 0 && b0.remaining().len() > 0
                    && ak == a0.remaining()[0].0 && av == a0.remaining()[0].1
                    && bk == b0.remaining()[0].0 && bv == b0.remaining()[0].1
                    && a1.remaining() == a0.remaining().drop_first()
                    && b1.remaining() == b0.remaining().drop_first(),
            _ => false,
        },
    ensures
        step_ok(pending_model(rest).push(frame_model(before)), pending, Ordering::Equal, equality),
{
    reveal(step_ok);
    let value = CompareFrame::Value(av, bv);
    let key = CompareFrame::Value(ak, bk);
    lemma_frame_model(before);
    lemma_frame_model(after);
    lemma_frame_model(value);
    lemma_frame_model(key);
    lemma_pending_push(rest, after);
    lemma_pending_push(rest.push(after), value);
    lemma_pending_push(rest.push(after).push(value), key);
    if let (CompareFrame::Object(a0, b0), CompareFrame::Object(a1, b1)) = (before, after) {
        lemma_canon_entries(a0.remaining());
        lemma_canon_entries(b0.remaining());
        lemma_expand_object(
            pending_model(rest),
            canon_entries(a0.remaining()),
            canon_entries(b0.remaining()),
            canon(ak@),
            canon(av@),
            canon(bk@),
            canon(bv@),
        );
    }
}

spec fn byte_chunk(bytes: Seq<u8>, index: int) -> Seq<u8> {
    let start = 256 * index;
    bytes.subrange(start, min_len(bytes, start + 256))
}

spec fn byte_chunk_count(bytes: Seq<u8>) -> int {
    (bytes.len() as int + 255) / 256
}

// The number of chunk pairs produced by zipping the chunks of both strings.
spec fn byte_chunk_pairs(a: Seq<u8>, b: Seq<u8>) -> int {
    if byte_chunk_count(a) < byte_chunk_count(b) {
        byte_chunk_count(a)
    } else {
        byte_chunk_count(b)
    }
}

spec fn byte_prefix_len(bytes: Seq<u8>, count: int) -> int {
    min_len(bytes, 256 * count)
}

// Once every chunk pair is equal, the strings compare by length.
proof fn lemma_chunks_exhausted(a: Seq<u8>, b: Seq<u8>)
    requires
        a.take(byte_prefix_len(a, byte_chunk_pairs(a, b)))
            == b.take(byte_prefix_len(b, byte_chunk_pairs(a, b))),
    ensures
        bytes_cmp(a, b) == cmp_int(a.len() as int, b.len() as int),
{
    let count = byte_chunk_pairs(a, b);
    if byte_chunk_count(a) <= byte_chunk_count(b) {
        assert(a.take(byte_prefix_len(a, count)) =~= a);
        lemma_bytes_cmp_prefix(a, b);
    } else {
        assert(b.take(byte_prefix_len(b, count)) =~= b);
        lemma_bytes_cmp_prefix(b, a);
        lemma_bytes_cmp_antisym(a, b);
    }
}

} // verus!

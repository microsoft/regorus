//! Fallible, iterative lowering of the owned DSL into the canonical portable tables.

use crate::compile::FieldResolver;
use crate::errors::{CompileError, HistoryError};
use crate::flat::{FlatBuilder, FlatHead, FlatPair, FlatRegex, FlatRule, FlatTerm, FlatTest};
use crate::limits::{Limits, NodeBudget};
use crate::observation::ObservationWorld;
use crate::scope::VariableScope;
use alloc::vec::Vec;
use history_syntax::{
    Comparison, Component, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{
    compile::*,
    spec::semantics as dsl,
    verify::{
        dsl::*,
        flatten::*,
        history_specs::{no_invariant_compile_failure, no_invariant_failure},
    },
};
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::*;

#[cfg(verus_keep_ghost)]
verus! {
    broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};
}

// Only borrowed source nodes enter the work stack: every failure leaves caller-owned trees intact.
#[verus_verify]
pub(crate) enum Work<'a> {
    Regex(&'a RegexExpr),
    Test(&'a TestExpr),
    FinishRegex(&'a RegexExpr, usize),
    FinishTest(&'a TestExpr, usize),
}

#[verus_verify]
#[verus_spec(result => ensures
    result is Ok ==> final(values)@ == old(values)@.push(value),
    result is Err ==> final(values)@ == old(values)@,
    no_invariant_failure(result),
    !(result matches Err(HistoryError::InvalidPolicy { .. })),
    result matches Err(error) ==> crate::spec::semantics::resource_error(error),
)]
fn push<T, L: Limits>(
    values: &mut Vec<T>,
    value: T,
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<(), HistoryError> {
    match world.try_reserve_vec(values, 1) {
        Ok(()) => {}
        Err(_) => return Err(HistoryError::AllocationFailed),
    }
    limits.enforce_memory()?;
    values.push(value);
    Ok(())
}

#[verus_verify]
#[verus_spec(result => ensures
    start <= old(values)@.len() ==> no_invariant_failure(result),
    !(result matches Err(HistoryError::InvalidPolicy { .. })),
    start <= old(values)@.len() ==> (result matches Err(error) ==> crate::spec::semantics::resource_error(error)),
    match result {
        Ok(children) => start <= old(values)@.len()
            && children@ == old(values)@.subrange(start as int, old(values)@.len() as int)
            && final(values)@ == old(values)@.subrange(0, start as int),
        Err(_) => final(values)@ == old(values)@,
    },
)]
fn take_children<L: Limits>(
    values: &mut Vec<u32>,
    start: usize,
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<Vec<u32>, HistoryError> {
    if start > values.len() {
        return Err(HistoryError::invariant("invalid source operand range"));
    }
    let count = values.len() - start;
    let mut children = Vec::new();
    match world.try_reserve_vec_exact(&mut children, count) {
        Ok(()) => {}
        Err(_) => return Err(HistoryError::AllocationFailed),
    }
    limits.enforce_memory()?;
    let mut index = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= index <= values@.len(),
            children@ == values@.subrange(start as int, index as int),
        decreases values@.len() - index,
    ))]
    while index < values.len() {
        limits.checkpoint()?;
        children.push(values[index]);
        index += 1;
    }
    values.truncate(start);
    Ok(children)
}

verus! {
fn resolve_pattern_field<R: FieldResolver>(
    resolver: &mut R, field: &str, pattern: &Pattern,
    #[cfg(verus_keep_ghost)] Ghost(ctx): Ghost<(RegistryView, RuleView)>,
) -> (result: Result<Component, CompileError>)
    requires registry_wf(old(resolver).fields(), old(resolver).capacity_spec()),
        registry_wf(ctx.0, old(resolver).capacity_spec()), registry_from(ctx.0, old(resolver).fields(), ctx.1),
        dsl::rule_occurrences(ctx.1).contains((field@, pattern@)),
    ensures final(resolver).capacity_spec() == old(resolver).capacity_spec(),
        registry_wf(final(resolver).fields(), old(resolver).capacity_spec()), registry_from(ctx.0, final(resolver).fields(), ctx.1),
        registry_extends(old(resolver).fields(), final(resolver).fields()),
        result matches Ok(c) ==> field_at_coord(final(resolver).fields(), c, field@)
            && (pattern@ matches PatternView::Constant(v) ==> final(resolver).fields()[c.0 as int].1 == Some(value_ty(v))),
        result matches Err(e) ==> compile_error(e, ctx.1, ctx.0, old(resolver).capacity_spec()),
{
    let ty = match pattern { Pattern::Constant(v) => Some(v.ty()), Pattern::Variable(_) => None };
    let ghost a = resolver.fields();
    let ghost cap = resolver.capacity_spec();
    let res = resolver.resolve(field, ty);
    proof {
        let rows = dsl::rule_occurrences(ctx.1);
        let k = rows.index_of((field@, pattern@));
        assert(dsl::occurrence_names(rows)[k] == field@);
        dsl::occurrence_names(rows).to_set_ensures();
        assert(dsl::rule_fields(ctx.1).contains(field@));
        lemma_registry_transitive(ctx.0, a, resolver.fields());
        match res {
            Ok(_) => {
                assert forall|f: FieldView| #[trigger] registry_ty(resolver.fields()).contains_key(f) && !registry_ty(ctx.0).contains_key(f) implies
                    exists|v: ValueView| rows.contains((f, PatternView::Constant(v))) && value_ty(v) == registry_ty(resolver.fields())[f] by {
                    if f == field@ {
                        if let PatternView::Constant(v) = pattern@ { assert(rows.contains((f, PatternView::Constant(v)))); }
                    }
                }
            },
            Err(HistoryError::FieldType { .. }) => if let PatternView::Constant(v) = pattern@ { lemma_type_failure(ctx.1, ctx.0, a, cap, field@, v); },
            Err(HistoryError::FieldCapacity { .. }) => {
                lemma_capacity_failure(ctx.1, ctx.0, a, cap, field@);
                lemma_registry_monotone(ctx.0, a, cap);
            },
            _ => {},
        }
    }
    Ok(res?)
}

#[verifier::rlimit(30)]
fn flatten_head<'a, R: FieldResolver, L: Limits>(
    head: &'a Head, scope: &mut VariableScope<'a>, resolver: &mut R,
    limits: &mut L, world: &mut ObservationWorld,
    #[cfg(verus_keep_ghost)] Ghost(rule): Ghost<RuleView>,
) -> (result: Result<Vec<FlatHead<Value>>, CompileError>)
    requires registry_wf(old(resolver).fields(), old(resolver).capacity_spec()),
        rule.head == head@, old(scope).wf(), old(scope).arity_spec() == old(resolver).capacity_spec(),
        forall|c: Component| #[trigger] old(scope).name_spec(c) is None,
    ensures final(resolver).capacity_spec() == old(resolver).capacity_spec(),
        registry_wf(final(resolver).fields(), old(resolver).capacity_spec()), registry_from(old(resolver).fields(), final(resolver).fields(), rule),
        result matches Ok(flat) ==> flat@.len() == old(resolver).capacity_spec() && head_represents(flat@, head@, final(resolver).fields())
            && scope_matches(*final(scope), head@, final(resolver).fields()) && dsl::head_scoped(head@)
            && final(scope).arity_spec() == old(resolver).capacity_spec(),
        result matches Err(e) ==> compile_error(e, rule, old(resolver).fields(), old(resolver).capacity_spec()),
{
    let cap = resolver.capacity();
    let mut flat = Vec::new();
    if world.try_reserve_vec_exact(&mut flat, cap).is_err() {
        return Err(HistoryError::AllocationFailed.into());
    }
    limits.enforce_memory().map_err(HistoryError::from)?;
    while flat.len() < cap
        invariant flat.len() <= cap, forall|i: int| 0 <= i < flat.len() ==> #[trigger] flat@[i] is Any,
        decreases cap - flat.len(),
    {
        flat.push(FlatHead::Any);
    }
    let rows = head.fields();
    let mut j = 0;
    let ghost initial = resolver.fields(); let ghost ctx = (initial, rule);
    assert(head@.take(0) =~= Seq::empty());
    while j < rows.len()
        invariant j <= rows.len(), rows@ == head.0@, rule.head == head@, initial == old(resolver).fields(), ctx == (initial, rule),
            registry_wf(initial, cap as nat), cap == resolver.capacity_spec() == old(resolver).capacity_spec(), scope.arity_spec() == cap,
            registry_from(initial, resolver.fields(), rule), flat.len() == cap,
            head_represents(flat@, head@.take(j as int), resolver.fields()), dsl::head_scoped(head@.take(j as int)),
            scope_matches(*scope, head@.take(j as int), resolver.fields()),
        decreases rows.len() - j,
    {
        limits.checkpoint().map_err(HistoryError::from)?;
        let (f, pat) = &rows[j];
        let ghost prior = resolver.fields(); let ghost prefix = head@.take(j as int); let ghost prevflat = flat@;
        assert(head@[j as int] == (f@, pat@));
        assert(dsl::rule_occurrences(rule)[j as int] == (f@, pat@));
        #[cfg(verus_keep_ghost)]
        let c = resolve_pattern_field(resolver, f.as_str(), pat, Ghost(ctx))?;
        #[cfg(not(verus_keep_ghost))]
        let c = resolve_pattern_field(resolver, f.as_str(), pat)?;
        proof {
            lemma_head_extension(flat@, prefix, prior, resolver.fields());
            lemma_scope_extension(*scope, flat@, prefix, prior, resolver.fields());
        }
        let idx = c.index();
        if !matches!(flat[idx], FlatHead::Any) {
            proof { let k = choose|k: int| 0 <= k < prefix.len() && slot_for(flat@, resolver.fields(), idx as int, prefix[k]); assert(head@[k].0 == f@); }
            return Err(CompileError::DuplicateHeadField{ field: f.clone() });
        }
        let ghost previous = *scope;
        proof {
            assert forall|k: int| 0 <= k < prefix.len() implies (#[trigger] prefix[k]).0 != f@ by {
                let m = choose|m: int| slot_for(flat@, resolver.fields(), m, prefix[k]);
                if prefix[k].0 == f@ { assert(m == idx); }
            }
        }
        let slot = match pat {
            Pattern::Constant(v) => FlatHead::Constant(v.clone()),
            Pattern::Variable(x) => {
                proof {
                    if scope.conflicts(c, x@) {
                        let i = choose|i: int| 0 <= i < scope.arity_spec() && i != c.0 && #[trigger] scope.has_name(Component(i as u8), x@);
                        let k = prefix.index_of((resolver.fields()[i].0, PatternView::Variable(x@)));
                        assert(head@[k] == prefix[k]); assert(head@[k].1 == PatternView::Variable(x@)); assert(head@[j as int].1 == PatternView::Variable(x@));
                    }
                }
                scope.bind(c, x.as_str())?;
                FlatHead::Bind
            },
        };
        flat[idx] = slot;
        proof {
            let next = head@.take(j + 1); let fields = resolver.fields();
            assert(next =~= prefix.push((f@, pat@)));
            lemma_registry_at(fields, cap as nat, idx as int); lemma_registry_named(fields, f@);
            assert(row_installed((f@, pat@), fields));
            lemma_install_head_slot(prevflat, flat@, prefix, (f@, pat@), idx as int, fields);
            lemma_install_head_scope(previous, *scope, prevflat, prefix, (f@, pat@), c, fields);
        }
        j += 1;
    }
    assert(head@.take(j as int) =~= head@);
    Ok(flat)
}

#[verifier::rlimit(30)]
fn flatten_leaf<R: FieldResolver, L: Limits>(
    test: &TestExpr, scope: &VariableScope<'_>, builder: &mut FlatBuilder<Value>,
    resolver: &mut R, limits: &mut L, world: &mut ObservationWorld,
    #[cfg(verus_keep_ghost)] Ghost(ctx): Ghost<(RegistryView, RuleView)>,
) -> (result: Result < u32, CompileError>)
    requires test is True || test is False || test is Atom, old(builder).wf(),
        registry_wf(ctx.0, old(resolver).capacity_spec()), registry_from(ctx.0, old(resolver).fields(), ctx.1),
        registry_wf(old(resolver).fields(), old(resolver).capacity_spec()), old(builder).head_view().len() == old(resolver).capacity_spec(),
        head_represents(old(builder).head_view(), ctx.1.head, old(resolver).fields()), dsl::head_scoped(ctx.1.head),
        scope_matches(*scope, ctx.1.head, old(resolver).fields()), scope.arity_spec() == old(resolver).capacity_spec(),
        test_constants_within(test@, ctx.1.tail), dsl::regex_scoped(ctx.1.tail, ctx.1.head) ==> dsl::test_scoped(test@, ctx.1.head),
    ensures final(resolver).capacity_spec() == old(resolver).capacity_spec(), registry_wf(final(resolver).fields(), old(resolver).capacity_spec()),
        registry_from(ctx.0, final(resolver).fields(), ctx.1), registry_extends(old(resolver).fields(), final(resolver).fields()),
        result matches Err(e) ==> compile_error(e, ctx.1, ctx.0, old(resolver).capacity_spec()),
        result matches Ok(id) ==> final(builder).wf() && final(builder).head_view() == old(builder).head_view()
            && final(builder).regexes_view() == old(builder).regexes_view()
            && old(builder).tests_view().len() <= final(builder).tests_view().len() <= old(builder).tests_view().len() + test_cost(test@)
            && final(builder).tests_view().take(old(builder).tests_view().len() as int) == old(builder).tests_view()
            && test_represents(final(builder).tests_view(), id as nat, test@, ctx.1.head, final(resolver).fields())
            && forall|i: int| old(builder).tests_view().len() <= i < final(builder).tests_view().len() ==>
                flat_test_within(#[trigger] final(builder).tests_view()[i], ctx.1.tail, final(resolver).fields()),
{
    let ghost a = resolver.fields();
    let ghost cap = resolver.capacity_spec();
    let ghost h = ctx.1.head;
    let ghost prior = builder.tests_view();
    let node = match test {
        TestExpr::True => FlatTest::Bool(true), TestExpr::False => FlatTest::Bool(false),
        TestExpr::Atom { comparison, pattern: atom } => {
            let ghost row = (atom.field@, atom.pattern@);
            proof {
                reveal_with_fuel(test_view, 2); reveal_with_fuel(dsl::test_occurrences, 2);
                assert(test@ == (TestView::Atom { comparison:*comparison, pattern: atom@ }));
                lemma_test_occurrences(test@);
                assert(dsl::test_occurrences(test@) == seq![(atom@.field, atom@.pattern)]);
                assert(dsl::test_occurrences(test@)[0] == row);
                assert(dsl::test_occurrences(test@).contains(row));
                let j = dsl::regex_occurrences(ctx.1.tail).index_of(row);
                assert(dsl::rule_occurrences(ctx.1)[ctx.1.head.len() + j] == row);
            }
            #[cfg(verus_keep_ghost)]
            let field = resolve_pattern_field(resolver, atom.field.as_str(), &atom.pattern, Ghost(ctx))?;
            #[cfg(not(verus_keep_ghost))]
            let field = resolve_pattern_field(resolver, atom.field.as_str(), &atom.pattern)?;
            proof {
                lemma_scope_extension(*scope, builder.head_view(), h, a, resolver.fields());
                lemma_head_extension(builder.head_view(), h, a, resolver.fields());
            }
            let term = match &atom.pattern {
                Pattern::Constant(v) => FlatTerm::Constant(v.clone()),
                Pattern::Variable(x) => {
                    proof {
                        lemma_head_pattern_lookup(h, atom.field@);
                        assert(scope.has_name(field, x@) <==> h.contains((atom.field@, PatternView::Variable(x@)))) by {
                            assert(Component(field.0 as u8) == field);
                        }
                        if dsl::regex_scoped(ctx.1.tail, h) {
                            reveal_with_fuel(dsl::test_scoped, 2); reveal_with_fuel(test_view, 2);
                            assert(dsl::atom_scoped(atom@, h));
                            assert(scope.has_name(field, x@));
                        }
                    }
                    let c = scope.resolve(field, x.as_str())?;
                    proof {
                        assert(scope.has_name(field, x@)); assert(h.contains((atom.field@, PatternView::Variable(x@))));
                        let j = h.index_of((atom.field@, PatternView::Variable(x@)));
                        lemma_head_pattern_at(h, j);
                        let k = choose|k: int| slot_for(builder.head_view(), resolver.fields(), k, h[j]);
                        assert(k == c.0);
                    }
                    FlatTerm::Variable(c)
                },
            };
            let positive = matches!(comparison, Comparison::Eq);
            let compare = FlatTest::Atom { field, term, positive };
            proof { assert(atom_term_represents(field, term, atom@, h, resolver.fields())); }
            if positive {
                compare
            } else {
                let different = builder.test(compare, limits, world)?;
                let present = builder.test(
                    FlatTest::Atom { field, term: FlatTerm::Absent, positive: false }, limits, world,
                )?;
                let mut ids = Vec::new();
                if world.try_reserve_vec_exact(&mut ids, 2).is_err() {
                    return Err(HistoryError::AllocationFailed.into());
                }
                limits.enforce_memory().map_err(HistoryError::from)?;
                ids.push(different);
                ids.push(present);
                assert(ids@ =~= seq![different, present]);
                FlatTest::And(ids)
            }
        },
        _ => return Err(HistoryError::invariant("invalid source test leaf").into()),
    };
    let id = builder.test(node, limits, world)?;
    proof {
        assert(builder.tests_view().take(prior.len() as int) =~= prior);
        assert forall|i: int| prior.len() <= i < builder.tests_view().len() implies flat_test_within(#[trigger] builder.tests_view()[i], ctx.1.tail, resolver.fields()) by {
            if i == prior.len() { } else if i == prior.len() + 1 {} else { assert(i == id); }
        }
        reveal_with_fuel(test_represents, 2);
    }
    Ok(id)
}
} // verus!

#[verus_verify]
#[verus_spec(result => ensures result is Ok ==> forall|ts, rs|
    run_work(final(work)@, ts, rs) == run_work(old(work)@, ts,
        rs + regex_views(children@)),
    result is Ok ==> work_cost(final(work)@) == work_cost(old(work)@)
        + regex_forest_cost(regex_views(children@)),
    no_invariant_failure(result),
    !(result matches Err(HistoryError::InvalidPolicy { .. })),
    result matches Err(error) ==> crate::spec::semantics::resource_error(error),
    result is Ok ==> forall|head| work_scoped(old(work)@, head)
        && (forall|i: int| 0 <= i < children@.len()
            ==> crate::spec::semantics::regex_scoped(children@[i]@, head))
        ==> work_scoped(final(work)@, head),
    result is Ok ==> forall|tail| work_within(old(work)@, tail)
        && (forall|i: int| 0 <= i < children@.len() ==> regex_constants_within(children@[i]@, tail))
        ==> work_within(final(work)@, tail),
)]
fn schedule_regexes<'a, L: Limits>(
    work: &mut Vec<Work<'a>>,
    children: &'a [RegexExpr],
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<(), HistoryError> {
    proof_decl! { let ghost before = work@; }
    let mut index = children.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= children@.len(),
            forall|ts, rs| run_work(work@, ts, rs)
                == run_work(before, ts, rs + regex_views(children@.subrange(index as int, children@.len() as int))),
            work_cost(work@) == work_cost(before)
                + regex_forest_cost(regex_views(children@.subrange(index as int, children@.len() as int))),
            forall|head| work_scoped(before, head)
                && (forall|i: int| 0 <= i < children@.len()
                    ==> crate::spec::semantics::regex_scoped(children@[i]@, head))
                ==> work_scoped(work@, head),
            forall|tail| work_within(before, tail)
                && (forall|i: int| 0 <= i < children@.len() ==> regex_constants_within(children@[i]@, tail))
                ==> work_within(work@, tail),
        decreases index,
    ))]
    while index > 0 {
        limits.checkpoint()?;
        proof_decl! { let ghost previous = work@; }
        index -= 1;
        push(work, Work::Regex(&children[index]), limits, world)?;
        proof! {
            assert(work@.drop_last() =~= previous);
            assert forall|head| work_scoped(before, head)
                && (forall|i: int| 0 <= i < children@.len()
                    ==> crate::spec::semantics::regex_scoped(children@[i]@, head))
                implies work_scoped(work@, head) by {
                lemma_work_scoped_push(previous, Work::Regex(&children[index as int]), head);
            }
            assert forall|tail| work_within(before, tail)
                && (forall|i: int| 0 <= i < children@.len() ==> regex_constants_within(children@[i]@, tail))
                implies work_within(work@, tail) by {
                lemma_work_within_push(previous, Work::Regex(&children[index as int]), tail);
            }
            assert(match work@.last() { Work::Regex(source) => source@ == children@[index as int]@, _ => false });
            reveal_with_fuel(regex_forest_cost, 2);
            let suffix = regex_views(children@.subrange(index as int + 1, children@.len() as int));
            assert(regex_views(children@.subrange(index as int, children@.len() as int))
                =~= seq![children@[index as int]@] + suffix);
            lemma_regex_forest_cost_append(seq![children@[index as int]@], suffix);
            reveal_with_fuel(run_work, 2);
            reveal_with_fuel(work_cost, 2);
            assert forall|ts, rs| run_work(work@, ts, rs)
                == run_work(before, ts, rs + regex_views(children@.subrange(index as int, children@.len() as int))) by {
                assert(run_work(work@, ts, rs)
                    == run_work(previous, ts, rs.push(children@[index as int]@)));
                assert(rs.push(children@[index as int]@) + suffix
                    =~= rs + regex_views(children@.subrange(index as int, children@.len() as int)));
            }
            assert(work_cost(work@) == work_cost(previous) + regex_cost(children@[index as int]@));
        }
    }
    proof! { assert(children@.subrange(0, children@.len() as int) =~= children@); }
    Ok(())
}

#[verus_verify]
#[verus_spec(result => ensures result is Ok ==> forall|ts, rs|
    run_work(final(work)@, ts, rs) == run_work(old(work)@,
        ts + test_views(children@), rs),
    result is Ok ==> work_cost(final(work)@) == work_cost(old(work)@)
        + test_forest_cost(test_views(children@)),
    no_invariant_failure(result),
    !(result matches Err(HistoryError::InvalidPolicy { .. })),
    result matches Err(error) ==> crate::spec::semantics::resource_error(error),
    result is Ok ==> forall|head| work_scoped(old(work)@, head)
        && (forall|i: int| 0 <= i < children@.len()
            ==> crate::spec::semantics::test_scoped(children@[i]@, head))
        ==> work_scoped(final(work)@, head),
    result is Ok ==> forall|tail| work_within(old(work)@, tail)
        && (forall|i: int| 0 <= i < children@.len() ==> test_constants_within(children@[i]@, tail))
        ==> work_within(final(work)@, tail),
)]
fn schedule_tests<'a, L: Limits>(
    work: &mut Vec<Work<'a>>,
    children: &'a [TestExpr],
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<(), HistoryError> {
    proof_decl! { let ghost before = work@; }
    let mut index = children.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= children@.len(),
            forall|ts, rs| run_work(work@, ts, rs)
                == run_work(before, ts + test_views(children@.subrange(index as int, children@.len() as int)), rs),
            work_cost(work@) == work_cost(before)
                + test_forest_cost(test_views(children@.subrange(index as int, children@.len() as int))),
            forall|head| work_scoped(before, head)
                && (forall|i: int| 0 <= i < children@.len()
                    ==> crate::spec::semantics::test_scoped(children@[i]@, head))
                ==> work_scoped(work@, head),
            forall|tail| work_within(before, tail)
                && (forall|i: int| 0 <= i < children@.len() ==> test_constants_within(children@[i]@, tail))
                ==> work_within(work@, tail),
        decreases index,
    ))]
    while index > 0 {
        limits.checkpoint()?;
        proof_decl! { let ghost previous = work@; }
        index -= 1;
        push(work, Work::Test(&children[index]), limits, world)?;
        proof! {
            assert(work@.drop_last() =~= previous);
            assert forall|head| work_scoped(before, head)
                && (forall|i: int| 0 <= i < children@.len()
                    ==> crate::spec::semantics::test_scoped(children@[i]@, head))
                implies work_scoped(work@, head) by {
                lemma_work_scoped_push(previous, Work::Test(&children[index as int]), head);
            }
            assert forall|tail| work_within(before, tail)
                && (forall|i: int| 0 <= i < children@.len() ==> test_constants_within(children@[i]@, tail))
                implies work_within(work@, tail) by {
                lemma_work_within_push(previous, Work::Test(&children[index as int]), tail);
            }
            assert(match work@.last() { Work::Test(source) => source@ == children@[index as int]@, _ => false });
            reveal_with_fuel(test_forest_cost, 2);
            let suffix = test_views(children@.subrange(index as int + 1, children@.len() as int));
            assert(test_views(children@.subrange(index as int, children@.len() as int))
                =~= seq![children@[index as int]@] + suffix);
            lemma_test_forest_cost_append(seq![children@[index as int]@], suffix);
            reveal_with_fuel(run_work, 2);
            reveal_with_fuel(work_cost, 2);
            assert forall|ts, rs| run_work(work@, ts, rs)
                == run_work(before, ts + test_views(children@.subrange(index as int, children@.len() as int)), rs) by {
                assert(run_work(work@, ts, rs)
                    == run_work(previous, ts.push(children@[index as int]@), rs));
                assert(ts.push(children@[index as int]@) + suffix
                    =~= ts + test_views(children@.subrange(index as int, children@.len() as int)));
            }
            assert(work_cost(work@) == work_cost(previous) + test_cost(children@[index as int]@));
        }
    }
    proof! { assert(children@.subrange(0, children@.len() as int) =~= children@); }
    Ok(())
}

/// Lowers a rule through the borrowed-source flattener.
#[verus_verify]
#[verus_spec(result => requires registry_wf(old(resolver).fields(),old(resolver).capacity_spec()),
    ensures final(resolver).capacity_spec()==old(resolver).capacity_spec(),
    registry_wf(final(resolver).fields(),old(resolver).capacity_spec()),
    registry_from(old(resolver).fields(),final(resolver).fields(),rule@),
    no_invariant_compile_failure(result),
    result matches Err(e) ==> compile_error(e,rule@,old(resolver).fields(),old(resolver).capacity_spec()),
    result matches Ok(flat) ==> flattened(*rule,flat,final(resolver).fields()) && dsl::rule_wf(rule@)
        && ty_le(dsl::rule_ty(rule@),registry_ty(final(resolver).fields()))
        && flat.source.head@.len()==old(resolver).capacity_spec()
        && flat.source.tests@.len()+flat.source.regexes@.len()<=regex_cost(rule@.tail),
)]
pub fn flatten_rule<R: FieldResolver, L: Limits>(
    rule: &Rule,
    resolver: &mut R,
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<FlatRule<Value>, CompileError> {
    flatten_rule_parts(rule.mode, &rule.head, &rule.tail, resolver, limits, world)
}

/// Lowers borrowed syntax in source order without constructing an executable graph.
/// Resource failures propagate; well-scoped inputs cannot produce scope diagnostics.
/// The continuation invariant excludes internal stack and operand-guard failures.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(90))]
#[verus_spec(result => requires registry_wf(old(resolver).fields(),old(resolver).capacity_spec()),
    ensures final(resolver).capacity_spec()==old(resolver).capacity_spec(),
    registry_wf(final(resolver).fields(),old(resolver).capacity_spec()),
    registry_from(old(resolver).fields(),final(resolver).fields(),(Rule { mode,head:*source_head,tail:*source_tail })@),
    no_invariant_compile_failure(result),
    result matches Err(e) ==> compile_error(e,(Rule { mode,head:*source_head,tail:*source_tail })@,old(resolver).fields(),old(resolver).capacity_spec()),
    result matches Ok(flat) ==> flattened((Rule { mode,head:*source_head,tail:*source_tail }),flat,final(resolver).fields()) && dsl::rule_wf((Rule { mode,head:*source_head,tail:*source_tail })@)
        && ty_le(dsl::rule_ty((Rule { mode,head:*source_head,tail:*source_tail })@),registry_ty(final(resolver).fields()))
        && flat.source.head@.len()==old(resolver).capacity_spec()
        && flat.source.tests@.len()+flat.source.regexes@.len()<=regex_cost((Rule { mode,head:*source_head,tail:*source_tail })@.tail),
)]
pub fn flatten_rule_parts<R: FieldResolver, L: Limits>(
    mode: RuleMode,
    source_head: &Head,
    source_tail: &RegexExpr,
    resolver: &mut R,
    limits: &mut L,
    world: &mut ObservationWorld,
) -> Result<FlatRule<Value>, CompileError> {
    proof_decl! { let ghost rule = Rule { mode, head: *source_head, tail: *source_tail }; }
    limits.checkpoint().map_err(HistoryError::from)?;
    let mut nodes = NodeBudget::new(limits.rlimit());
    let capacity = resolver.capacity();
    let mut scope = VariableScope::new(capacity);
    proof_decl! { let ghost initial=resolver.fields(); let ghost rv=rule@; let ghost ctx=(initial,rv); }
    let head = flatten_head(
        source_head,
        &mut scope,
        resolver,
        limits,
        world,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr! { Ghost(rv) },
    )?;
    let mut builder = FlatBuilder::new(head);
    let mut work = Vec::new();
    let mut tests: Vec<u32> = Vec::new();
    let mut regexes: Vec<u32> = Vec::new();
    proof_decl! {
        let ghost mut test_sources = Seq::empty();
        let ghost mut regex_sources = Seq::empty();
    }
    push(&mut work, Work::Regex(source_tail), limits, world)?;
    proof! {
        reveal_with_fuel(work_cost, 2);
        assert(work_cost(work@) == regex_cost(rule.tail@));
        assert(run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@]))) by {
            reveal_with_fuel(run_work, 2);
        }
        if crate::spec::semantics::regex_scoped(rule.tail@, rule.head@) {
            assert(work_scoped(work@, rule.head@)) by { reveal(work_scoped); }
        }
        assert(work_within(work@, rule.tail@)) by { reveal(work_within); }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant builder.wf(), initial==old(resolver).fields(),ctx==(initial,rule@),
            capacity==old(resolver).capacity_spec(),resolver.capacity_spec()==capacity,scope.arity_spec()==capacity,
            registry_wf(initial,capacity as nat), registry_wf(resolver.fields(),capacity as nat),
            builder.head_view().len()==capacity,registry_from(initial,resolver.fields(),rule@),
            rule.head@ == source_head@, rule.tail@ == source_tail@,
            rule == (Rule { mode, head: *source_head, tail: *source_tail }),
            head_represents(builder.head_view(), rule.head@, resolver.fields()),
            crate::spec::semantics::head_scoped(rule.head@),
            scope_matches(scope, rule.head@, resolver.fields()),
            crate::spec::semantics::regex_scoped(rule.tail@, rule.head@)
                ==> work_scoped(work@, rule.head@),
            work_within(work@, rule.tail@),
            forall|i: int| 0 <= i < builder.tests_view().len()
                ==> flat_test_within(#[trigger] builder.tests_view()[i], rule.tail@, resolver.fields()),
            result_stacks(builder.tests_view(), builder.regexes_view(), tests@, regexes@,
                test_sources, regex_sources, rule.head@, resolver.fields()),
            run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@])),
            builder.tests_view().len() + builder.regexes_view().len() + work_cost(work@)
                <= regex_cost(rule.tail@),
        decreases work_cost(work@),
    ))]
    while !work.is_empty() {
        limits.checkpoint().map_err(HistoryError::from)?;
        proof_decl! {
            let ghost old_fields = resolver.fields();
            let ghost old_tests = builder.tests_view();
            let ghost old_regexes = builder.regexes_view();
            let ghost old_work = work@;
            let ghost old_test_ids = tests@;
            let ghost old_regex_ids = regexes@;
            let ghost old_test_sources = test_sources;
            let ghost old_regex_sources = regex_sources;
        }
        let task = match work.pop() {
            Some(task) => task,
            None => return Err(HistoryError::invariant("missing source work").into()),
        };
        proof! {
            assert(old_work =~= work@.push(task));
            assert(old_work.drop_last() =~= work@);
            lemma_run_work_step(old_work, test_sources, regex_sources);
            if crate::spec::semantics::regex_scoped(rule.tail@, rule.head@) {
                lemma_work_scoped_pop(old_work, rule.head@);
                assert(work_scoped(work@, rule.head@));
            }
            lemma_work_within_pop(old_work, rule.tail@);
            reveal_with_fuel(work_cost, 2);
            reveal_with_fuel(history_syntax::spec::records::regex_view, 2);
            reveal_with_fuel(history_syntax::spec::records::test_view, 2);
            reveal(regex_cost);
            reveal(test_cost);
        }
        if let Work::Regex(_) = task {
            nodes.spend(1).map_err(HistoryError::from)?;
        }
        match task {
            Work::Regex(regex) => match regex {
                RegexExpr::Empty | RegexExpr::All | RegexExpr::Epsilon => {
                    let node = match regex {
                        RegexExpr::Empty => FlatRegex::Empty,
                        RegexExpr::All => FlatRegex::All,
                        _ => FlatRegex::Epsilon,
                    };
                    let id = builder.regex(node, limits, world)?;
                    proof! {
                        assert(builder.tests_view().take(old_tests.len() as int) =~= old_tests);
                        assert(builder.regexes_view().take(old_regexes.len() as int) =~= old_regexes);
                        lemma_stack_extension(old_tests, builder.tests_view(), old_regexes, builder.regexes_view(),
                            old_test_ids, old_regex_ids, old_test_sources, old_regex_sources, rule.head@, old_fields, resolver.fields());
                        assert(regex_represents(builder.tests_view(), builder.regexes_view(), id as nat, regex@, rule.head@, resolver.fields()));
                    }
                    push(&mut regexes, id, limits, world)?;
                    proof! { regex_sources = regex_sources.push(regex@); }
                }
                RegexExpr::Test(test) => {
                    proof! {
                        lemma_visit_test_regex(work@, regex, test, tests.len(), test_sources, regex_sources, rule.head@, rule.tail@);
                        lemma_work_cost_push(work@, Work::FinishRegex(regex, tests.len()));
                        lemma_work_cost_push(work@.push(Work::FinishRegex(regex, tests.len())), Work::Test(test));
                    }
                    push(
                        &mut work,
                        Work::FinishRegex(regex, tests.len()),
                        limits,
                        world,
                    )?;
                    push(&mut work, Work::Test(test), limits, world)?;
                    proof! {
                        assert(run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@])));
                        assert(work_cost(work@) < work_cost(old_work));
                    }
                }
                RegexExpr::Star(child) | RegexExpr::Not(child) => {
                    proof! {
                        lemma_visit_unary_regex(work@, regex, child, regexes.len(), test_sources, regex_sources, rule.head@, rule.tail@);
                        lemma_work_cost_push(work@, Work::FinishRegex(regex, regexes.len()));
                        lemma_work_cost_push(work@.push(Work::FinishRegex(regex, regexes.len())), Work::Regex(child));
                    }
                    push(
                        &mut work,
                        Work::FinishRegex(regex, regexes.len()),
                        limits,
                        world,
                    )?;
                    push(&mut work, Work::Regex(child), limits, world)?;
                    proof! {
                        assert(run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@])));
                        assert(work_cost(work@) < work_cost(old_work));
                    }
                }
                RegexExpr::Concat(children)
                | RegexExpr::Union(children)
                | RegexExpr::Intersect(children) => {
                    proof! { match regex@ {
                        history_syntax::spec::records::RegexView::Concat(items) | history_syntax::spec::records::RegexView::Union(items)
                            | history_syntax::spec::records::RegexView::Intersect(items) => assert(items =~= regex_views(children@)),
                        _ => {},
                    } }
                    proof! {
                        lemma_finish_many_regex(work@, regex, regexes.len(), test_sources, regex_sources, regex_views(children@), rule.head@, rule.tail@);
                        if crate::spec::semantics::regex_scoped(rule.tail@, rule.head@) {
                            assert forall|i: int| 0 <= i < children@.len() implies
                                crate::spec::semantics::regex_scoped(children@[i]@, rule.head@) by {
                                assert(regex_views(children@)[i] == children@[i]@);
                            }
                        }
                        assert forall|i: int| 0 <= i < children@.len() implies
                            regex_constants_within(children@[i]@, rule.tail@) by {
                            assert(regex_views(children@)[i] == children@[i]@);
                        }
                        lemma_work_cost_push(work@, Work::FinishRegex(regex, regexes.len()));
                        assert(regex_cost(regex@) == 2 + regex_forest_cost(regex_views(children@)));
                    }
                    push(
                        &mut work,
                        Work::FinishRegex(regex, regexes.len()),
                        limits,
                        world,
                    )?;
                    schedule_regexes(&mut work, children, limits, world)?;
                    proof! {
                        assert(run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@])));
                        assert(work_cost(work@) < work_cost(old_work));
                    }
                }
            },
            Work::Test(test) => match test {
                TestExpr::True | TestExpr::False | TestExpr::Atom { .. } => {
                    let id = flatten_leaf(
                        test,
                        &scope,
                        &mut builder,
                        resolver,
                        limits,
                        world,
                        #[cfg(verus_keep_ghost)]
                        verus_exec_expr! { Ghost(ctx) },
                    )?;
                    proof! {
                        assert(builder.regexes_view().take(old_regexes.len() as int) =~= old_regexes);
                        lemma_scope_extension(scope,builder.head_view(),rule.head@,old_fields,resolver.fields());
                        lemma_head_extension(builder.head_view(),rule.head@,old_fields,resolver.fields());
                        lemma_stack_extension(old_tests,builder.tests_view(),old_regexes,builder.regexes_view(),
                            old_test_ids,old_regex_ids,old_test_sources,old_regex_sources,rule.head@, old_fields, resolver.fields());
                    }
                    push(&mut tests, id, limits, world)?;
                    proof! { test_sources = test_sources.push(test@); }
                }
                TestExpr::And(children) | TestExpr::Or(children) => {
                    proof! { match test@ {
                        history_syntax::spec::records::TestView::And(items) | history_syntax::spec::records::TestView::Or(items) =>
                            assert(items =~= test_views(children@)),
                        _ => {},
                    } }
                    proof! {
                        assert(test@ == history_syntax::spec::records::TestView::And(test_views(children@))
                            || test@ == history_syntax::spec::records::TestView::Or(test_views(children@)));
                        lemma_finish_test(work@, test, tests.len(), test_sources, regex_sources, test_views(children@), rule.head@, rule.tail@);
                        if crate::spec::semantics::regex_scoped(rule.tail@, rule.head@) {
                            assert forall|i: int| 0 <= i < children@.len() implies
                                crate::spec::semantics::test_scoped(children@[i]@, rule.head@) by {
                                assert(test_views(children@)[i] == children@[i]@);
                            }
                        }
                        assert forall|i: int| 0 <= i < children@.len() implies
                            test_constants_within(children@[i]@, rule.tail@) by {
                            assert(test_views(children@)[i] == children@[i]@);
                        }
                        assert(test_cost(test@) == 2 + test_forest_cost(test_views(children@)));
                    }
                    proof_decl! { let ghost prefix = work@; }
                    proof! { lemma_work_cost_push(prefix, Work::FinishTest(test, tests.len())); }
                    proof! { assert(work_cost(old_work) == work_cost(prefix) + test_cost(test@)); }
                    push(
                        &mut work,
                        Work::FinishTest(test, tests.len()),
                        limits,
                        world,
                    )?;
                    proof_decl! { let ghost finish = work@; }
                    proof! {
                        assert(finish.drop_last() =~= prefix);
                        assert(finish.last() is FinishTest);
                        assert(work_cost(finish) == work_cost(prefix) + 1);
                    }
                    schedule_tests(&mut work, children, limits, world)?;
                    proof! {
                        assert(run_work(work@, test_sources, regex_sources) == Some((Seq::empty(), seq![rule.tail@])));
                        assert(work_cost(work@) == work_cost(finish)
                            + test_forest_cost(test_views(children@)));
                        assert(work_cost(work@) < work_cost(old_work));
                    }
                }
            },
            Work::FinishTest(test, start) => {
                proof! {
                    assert(test@ is And || test@ is Or);
                    assert(start <= test_sources.len());
                    assert(start <= tests@.len());
                }
                let children = take_children(&mut tests, start, limits, world)?;
                proof_decl! { let ghost child_ids = children@; }
                let node = match test {
                    TestExpr::And(_) => FlatTest::And(children),
                    TestExpr::Or(_) => FlatTest::Or(children),
                    _ => return Err(HistoryError::invariant("invalid source test finish").into()),
                };
                proof! {
                    assert forall|i: int| 0 <= i < child_ids.len() implies
                        child_ids[i] < builder.tests_view().len() by {
                        assert(child_ids[i] == old_test_ids[start as int + i]);
                        assert(test_represents(builder.tests_view(), child_ids[i] as nat,
                            old_test_sources[start as int + i], rule.head@, resolver.fields()));
                    }
                    assert(crate::flat::verify::references_before(child_ids, builder.tests_view().len()));
                    assert(crate::flat::verify::test_wf(builder.head_view(), node, builder.tests_view().len()));
                }
                let id = builder.test(node, limits, world)?;
                proof! {
                    lemma_test_operands(builder.tests_view()[id as int]);
                    assert(builder.tests_view().take(old_tests.len() as int) =~= old_tests);
                    assert(builder.regexes_view().take(old_regexes.len() as int) =~= old_regexes);
                    lemma_stack_extension(old_tests, builder.tests_view(), old_regexes, builder.regexes_view(),
                        old_test_ids, old_regex_ids, old_test_sources, old_regex_sources, rule.head@, old_fields, resolver.fields());
                    let sources = match test@ {
                        history_syntax::spec::records::TestView::And(items) | history_syntax::spec::records::TestView::Or(items) => items,
                        _ => arbitrary(),
                    };
                    assert(old_test_sources.subrange(start as int, old_test_sources.len() as int) == sources);
                    assert forall|i: int| 0 <= i < sources.len() implies
                        test_represents(builder.tests_view(), child_ids[i] as nat, sources[i], rule.head@, resolver.fields()) by {
                        assert(child_ids[i] == old_test_ids[start as int + i]);
                        assert(sources[i] == old_test_sources[start as int + i]);
                    }
                    assert forall|i: int| 0 <= i < sources.len() implies
                        crate::spec::semantics::test_scoped(sources[i], rule.head@) by {
                        assert(test_represents(builder.tests_view(), child_ids[i] as nat, sources[i], rule.head@, resolver.fields()));
                    }
                    reveal_with_fuel(crate::spec::semantics::test_scoped, 2);
                    assert(crate::spec::semantics::test_scoped(test@, rule.head@));
                    assert(child_ids.len() == sources.len());
                    assert(crate::flat::verify::references_before(child_ids, id as nat));
                    assert(test_represents(builder.tests_view(), id as nat, test@, rule.head@, resolver.fields()));
                }
                push(&mut tests, id, limits, world)?;
                proof! { test_sources = test_sources.subrange(0, start as int).push(test@); }
            }
            Work::FinishRegex(regex, start) => {
                proof! {
                    assert(match regex@ {
                        history_syntax::spec::records::RegexView::Test(_) => test_sources.len() == start + 1,
                        history_syntax::spec::records::RegexView::Star(_) | history_syntax::spec::records::RegexView::Not(_)
                            => regex_sources.len() == start + 1,
                        history_syntax::spec::records::RegexView::Concat(_) | history_syntax::spec::records::RegexView::Union(_)
                            | history_syntax::spec::records::RegexView::Intersect(_) => start <= regex_sources.len(),
                        _ => false,
                    });
                }
                let node = match regex {
                    RegexExpr::Test(_) => {
                        proof! { assert(tests@.len() == start + 1); }
                        let child = match tests.pop() {
                            Some(child) => child,
                            None => {
                                return Err(
                                    HistoryError::invariant("missing source test operand").into()
                                );
                            }
                        };
                        proof! { test_sources = test_sources.drop_last(); }
                        FlatRegex::Test(child)
                    }
                    RegexExpr::Star(_) | RegexExpr::Not(_) => {
                        proof! { assert(regexes@.len() == start + 1); }
                        let child = match regexes.pop() {
                            Some(child) => child,
                            None => {
                                return Err(HistoryError::invariant(
                                    "missing source regex operand",
                                )
                                .into());
                            }
                        };
                        proof! { regex_sources = regex_sources.drop_last(); }
                        match regex {
                            RegexExpr::Star(_) => FlatRegex::Star(child),
                            _ => FlatRegex::Complement(child),
                        }
                    }
                    RegexExpr::Concat(_) | RegexExpr::Union(_) | RegexExpr::Intersect(_) => {
                        proof! { assert(start <= regexes@.len()); }
                        let children = take_children(&mut regexes, start, limits, world)?;
                        proof! { regex_sources = regex_sources.subrange(0, start as int); }
                        match regex {
                            RegexExpr::Concat(_) => FlatRegex::Concat(children),
                            RegexExpr::Union(_) => FlatRegex::Union(children),
                            _ => FlatRegex::Intersect(children),
                        }
                    }
                    _ => return Err(HistoryError::invariant("invalid source regex finish").into()),
                };
                proof_decl! { let ghost finished = node; }
                proof! {
                    lemma_regex_operands(node);
                    match node {
                        FlatRegex::Test(child) => {
                            assert(child == old_test_ids.last());
                            assert(test_represents(builder.tests_view(), child as nat,
                                old_test_sources.last(), rule.head@, resolver.fields()));
                        },
                        FlatRegex::Star(child) | FlatRegex::Complement(child) => {
                            assert(child == old_regex_ids.last());
                            assert(regex_represents(builder.tests_view(), builder.regexes_view(), child as nat,
                                old_regex_sources.last(), rule.head@, resolver.fields()));
                        },
                        FlatRegex::Concat(ref ids) | FlatRegex::Union(ref ids) | FlatRegex::Intersect(ref ids) => {
                            assert forall|i: int| 0 <= i < ids@.len() implies
                                ids@[i] < builder.regexes_view().len() by {
                                assert(ids@[i] == old_regex_ids[start as int + i]);
                                assert(regex_represents(builder.tests_view(), builder.regexes_view(), ids@[i] as nat,
                                    old_regex_sources[start as int + i], rule.head@, resolver.fields()));
                            }
                        },
                        _ => {},
                    }
                    assert(crate::flat::verify::regex_wf(node, builder.regexes_view().len(), builder.tests_view().len()));
                }
                let id = builder.regex(node, limits, world)?;
                proof! {
                    lemma_regex_operands(builder.regexes_view()[id as int]);
                    assert(builder.tests_view().take(old_tests.len() as int) =~= old_tests);
                    assert(builder.regexes_view().take(old_regexes.len() as int) =~= old_regexes);
                    lemma_stack_extension(old_tests, builder.tests_view(), old_regexes, builder.regexes_view(),
                        old_test_ids, old_regex_ids, old_test_sources, old_regex_sources, rule.head@, old_fields, resolver.fields());
                    match regex@ {
                        history_syntax::spec::records::RegexView::Test(source) => {
                            let child = match finished { FlatRegex::Test(id) => id, _ => arbitrary() };
                            assert(test_represents(builder.tests_view(), child as nat, source, rule.head@, resolver.fields()));
                        },
                        history_syntax::spec::records::RegexView::Star(source) | history_syntax::spec::records::RegexView::Not(source) => {
                            let child = match finished { FlatRegex::Star(id) | FlatRegex::Complement(id) => id, _ => arbitrary() };
                            assert(regex_represents(builder.tests_view(), builder.regexes_view(), child as nat, *source, rule.head@, resolver.fields()));
                        },
                        history_syntax::spec::records::RegexView::Concat(sources) | history_syntax::spec::records::RegexView::Union(sources)
                            | history_syntax::spec::records::RegexView::Intersect(sources) => {
                            let ids = match finished {
                                FlatRegex::Concat(ids) | FlatRegex::Union(ids) | FlatRegex::Intersect(ids) => ids@,
                                _ => arbitrary(),
                            };
                            assert(old_regex_sources.subrange(start as int, old_regex_sources.len() as int) == sources);
                            assert forall|i: int| 0 <= i < sources.len() implies
                                regex_represents(builder.tests_view(), builder.regexes_view(), ids[i] as nat, sources[i], rule.head@, resolver.fields()) by {
                                assert(ids[i] == old_regex_ids[start as int + i]);
                                assert(sources[i] == old_regex_sources[start as int + i]);
                            }
                            assert forall|i: int| 0 <= i < sources.len() implies
                                crate::spec::semantics::regex_scoped(sources[i], rule.head@) by {
                                assert(regex_represents(builder.tests_view(), builder.regexes_view(), ids[i] as nat, sources[i], rule.head@, resolver.fields()));
                            }
                        },
                        _ => {},
                    }
                    reveal_with_fuel(crate::spec::semantics::regex_scoped, 2);
                    assert(crate::spec::semantics::regex_scoped(regex@, rule.head@));
                    assert(regex_represents(builder.tests_view(), builder.regexes_view(), id as nat, regex@, rule.head@, resolver.fields()));
                }
                push(&mut regexes, id, limits, world)?;
                proof! { regex_sources = regex_sources.push(regex@); }
            }
        }
        proof! {
            reveal(result_stacks);
            reveal_with_fuel(work_cost, 2);
            assert(work_cost(work@) < work_cost(old_work));
            assert(builder.tests_view().len() + builder.regexes_view().len()
                + work_cost(work@) <= regex_cost(rule.tail@));
            assert forall|i: int| 0 <= i < builder.tests_view().len() implies
                flat_test_within(#[trigger] builder.tests_view()[i], rule.tail@, resolver.fields()) by {
                if i < old_tests.len() { assert(builder.tests_view()[i] == old_tests[i]); assert(flat_test_within(old_tests[i],rule.tail@,old_fields)); }
            }
        }
    }
    proof! {
        reveal(result_stacks);
        reveal_with_fuel(run_work, 1);
        assert(test_sources =~= Seq::empty());
        assert(regex_sources =~= seq![rule.tail@]);
        assert(tests@.len() == 0);
        assert(regexes@.len() == 1);
    }
    if regexes.len() != 1 || !tests.is_empty() {
        return Err(HistoryError::invariant("invalid source result stack").into());
    }
    proof_decl! { let ghost result_ids = regexes@; }
    let root = match regexes.pop() {
        Some(root) => root,
        None => return Err(HistoryError::invariant("missing source root").into()),
    };
    proof! {
        assert(result_ids =~= seq![root]);
        assert(regex_represents(builder.tests_view(), builder.regexes_view(), result_ids[0] as nat, regex_sources[0], rule.head@, resolver.fields()));
        assert(regex_represents(builder.tests_view(), builder.regexes_view(), root as nat, rule.tail@, rule.head@, resolver.fields()));
    }
    limits.checkpoint().map_err(HistoryError::from)?;
    let source: FlatPair<Value> = builder.finish(root)?;
    proof! {
        assert(head_represents(source.head@, rule.head@, resolver.fields()));
        assert(regex_represents(source.tests@, source.regexes@, source.root as nat, rule.tail@, rule.head@, resolver.fields()));
        assert(forall|i: int| 0 <= i < source.tests@.len() ==> flat_test_within(#[trigger] source.tests@[i], rule.tail@, resolver.fields()));
    }
    proof! { lemma_flattened_rule_types(rule,FlatRule { mode,source },resolver.fields()); }
    Ok(FlatRule { mode, source })
}

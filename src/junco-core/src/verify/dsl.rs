//! Laws of the record semantics and the field-local scope implementation.

use crate::spec::semantics::*;
use alloc::boxed::Box;
use history_syntax::spec::records::*;
use history_syntax::{Component, Rule};
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// Indexing the views of a rule sequence is the view of the indexed rule.
pub broadcast proof fn lemma_rule_views_index(rules: Seq<Rule>, i: int)
    requires 0 <= i < rules.len(),
    ensures #![trigger rule_views(rules)[i]] #![trigger rules[i]@] rule_views(rules)[i] == rules[i]@,
{}

/// Empty operators retain their different Boolean and language identities.
pub proof fn lemma_empty_operators(
    head: HeadView, candidate: RecordView, word: Seq<RecordView>,
)
    ensures
        test_sem(TestView::And(Seq::empty()), head, candidate, candidate),
        !test_sem(TestView::Or(Seq::empty()), head, candidate, candidate),
        !lang(RegexView::Union(Seq::empty()), head, candidate, word),
        lang(RegexView::Intersect(Seq::empty()), head, candidate, word),
        lang(RegexView::Concat(Seq::empty()), head, candidate, word) <==> word.len() == 0,
{
    if lang(RegexView::Concat(Seq::empty()), head, candidate, word) {
        let parts = choose|parts: Seq<Seq<RecordView>>|
            parts.len() == 0 && word == parts.flatten()
            && forall|i: int| 0 <= i < 0 ==> lang(RegexView::Empty, head, candidate, parts[i]);
        assert(parts =~= Seq::empty());
    }
    if word.len() == 0 {
        let parts: Seq<Seq<RecordView>> = Seq::empty();
        assert(word =~= parts.flatten());
        assert(lang(RegexView::Concat(Seq::empty()), head, candidate, word));
    }
}

proof fn lemma_star_test_lang(
    test: TestView, head: HeadView, candidate: RecordView, word: Seq<RecordView>,
)
    ensures
        lang(RegexView::Star(Box::new(RegexView::Test(test))), head, candidate, word)
            <==> forall|i: int| 0 <= i < word.len() ==> test_sem(test, head, candidate, word[i]),
    decreases word.len(),
{
    reveal_with_fuel(lang, 2);
    let star = RegexView::Star(Box::new(RegexView::Test(test)));
    if word.len() == 0 {
        let parts: Seq<Seq<RecordView>> = Seq::empty();
        assert(word =~= parts.flatten());
        assert(forall|i: int| 0 <= i < parts.len() ==>
            lang(RegexView::Test(test), head, candidate, parts[i]));
        assert(lang(star, head, candidate, word));
    } else {
        let rest = word.drop_first();
        lemma_star_test_lang(test, head, candidate, rest);
        if lang(star, head, candidate, word) {
            let parts = choose|parts: Seq<Seq<RecordView>>|
                word == parts.flatten()
                && forall|i: int| 0 <= i < parts.len() ==>
                    lang(RegexView::Test(test), head, candidate, parts[i]);
            assert(parts.len() > 0);
            assert(lang(RegexView::Test(test), head, candidate, parts[0]));
            assert(parts[0].len() == 1);
            let tail = parts.drop_first();
            assert(word == parts[0] + tail.flatten());
            assert(word[0] == parts[0][0]);
            assert(parts[0] =~= seq![word[0]]);
            assert(rest =~= tail.flatten());
            assert forall|i: int| 0 <= i < tail.len() implies
                lang(RegexView::Test(test), head, candidate, tail[i]) by {
                assert(tail[i] == parts[i + 1]);
            }
            assert(lang(star, head, candidate, rest));
            assert forall|i: int| 0 <= i < word.len() implies
                test_sem(test, head, candidate, word[i]) by {
                if i > 0 {
                    assert(rest[i - 1] == word[i]);
                    assert(test_sem(test, head, candidate, rest[i - 1]));
                }
            }
        }
        if forall|i: int| 0 <= i < word.len() ==> test_sem(test, head, candidate, word[i]) {
            assert forall|i: int| 0 <= i < rest.len() implies
                test_sem(test, head, candidate, rest[i]) by {
                assert(rest[i] == word[i + 1]);
            }
            assert(lang(star, head, candidate, rest));
            let tail = choose|tail: Seq<Seq<RecordView>>|
                rest == tail.flatten()
                && forall|i: int| 0 <= i < tail.len() ==>
                    lang(RegexView::Test(test), head, candidate, tail[i]);
            let parts = seq![seq![word[0]]] + tail;
            assert(parts.drop_first() =~= tail);
            assert(word =~= seq![word[0]] + rest);
            assert(parts.flatten() == word);
            assert forall|i: int| 0 <= i < parts.len() implies
                lang(RegexView::Test(test), head, candidate, parts[i]) by {
                if i > 0 {
                    assert(parts[i] == tail[i - 1]);
                } else {
                    assert(parts[i] == seq![word[0]]);
                }
            }
            assert(lang(star, head, candidate, word));
        }
    }
}

/// A setter followed by a stable suffix; the setter need not be unique or disjoint from stable.
/// The empty word cannot match because the setter consumes exactly one event.
#[verifier::spinoff_prover]
pub proof fn lemma_last_state_change_lang(
    setter: TestView, stable: TestView, head: HeadView,
    candidate: RecordView, word: Seq<RecordView>,
)
    ensures
        lang(RegexView::Concat(seq![RegexView::All, RegexView::Test(setter),
            RegexView::Star(Box::new(RegexView::Test(stable)))]), head, candidate, word)
        <==> exists|i: int| 0 <= i < word.len()
            && test_sem(setter, head, candidate, word[i])
            && forall|j: int| i < j < word.len() ==> test_sem(stable, head, candidate, word[j]),
{
    reveal_with_fuel(lang, 2);
    reveal_with_fuel(Seq::flatten, 4);
    let children = seq![RegexView::All, RegexView::Test(setter),
        RegexView::Star(Box::new(RegexView::Test(stable)))];
    let regex = RegexView::Concat(children);
    if lang(regex, head, candidate, word) {
        let parts = choose|parts: Seq<Seq<RecordView>>|
            parts.len() == children.len() && word == parts.flatten()
            && forall|k: int| 0 <= k < children.len() ==>
                lang(children[k], head, candidate, parts[k]);
        assert(lang(children[1], head, candidate, parts[1]));
        assert(parts[1].len() == 1);
        assert(parts =~= seq![parts[0], parts[1], parts[2]]);
        assert(parts.flatten() == parts[0] + parts[1] + parts[2]);
        let i = parts[0].len() as int;
        assert(0 <= i < word.len());
        assert(word[i] == parts[1][0]);
        assert(test_sem(setter, head, candidate, word[i]));
        assert(lang(children[2], head, candidate, parts[2]));
        lemma_star_test_lang(stable, head, candidate, parts[2]);
        assert forall|j: int| i < j < word.len() implies
            test_sem(stable, head, candidate, word[j]) by {
            assert(0 <= j - i - 1 < parts[2].len());
            assert(word[j] == parts[2][j - i - 1]);
            assert(test_sem(stable, head, candidate, parts[2][j - i - 1]));
        }
        assert(exists|i: int| 0 <= i < word.len()
            && test_sem(setter, head, candidate, word[i])
            && forall|j: int| i < j < word.len() ==> test_sem(stable, head, candidate, word[j]));
    }
    if exists|i: int| 0 <= i < word.len()
        && test_sem(setter, head, candidate, word[i])
        && forall|j: int| i < j < word.len() ==> test_sem(stable, head, candidate, word[j]) {
        let i = choose|i: int| 0 <= i < word.len()
            && test_sem(setter, head, candidate, word[i])
            && forall|j: int| i < j < word.len() ==> test_sem(stable, head, candidate, word[j]);
        let prefix = word.take(i);
        let suffix = word.skip(i + 1);
        word.lemma_split_at(i);
        word.skip(i).lemma_split_at(1);
        assert(word.skip(i).take(1) =~= seq![word[i]]);
        assert(word.skip(i).skip(1) =~= suffix);
        assert(word == prefix + seq![word[i]] + suffix);
        assert forall|j: int| 0 <= j < suffix.len() implies
            test_sem(stable, head, candidate, suffix[j]) by {
            assert(suffix[j] == word[i + 1 + j]);
            assert(test_sem(stable, head, candidate, word[i + 1 + j]));
        }
        lemma_star_test_lang(stable, head, candidate, suffix);
        let parts = seq![prefix, seq![word[i]], suffix];
        assert(parts.flatten() == word);
        assert forall|k: int| 0 <= k < children.len() implies
            lang(children[k], head, candidate, parts[k]) by {
            if k == 0 {
                assert(children[k] == RegexView::All);
            } else if k == 1 {
                assert(children[k] == RegexView::Test(setter));
                assert(parts[k] == seq![word[i]]);
            } else {
                assert(k == 2);
                assert(children[k] == RegexView::Star(Box::new(RegexView::Test(stable))));
                assert(parts[k] == suffix);
            }
        }
        assert(lang(regex, head, candidate, word));
    }
}

pub proof fn lemma_complement_is_whole_word(
    regex: RegexView, head: HeadView, candidate: RecordView, word: Seq<RecordView>,
)
    ensures lang(RegexView::Not(Box::new(regex)), head, candidate, word)
        <==> !lang(regex, head, candidate, word),
{}


pub proof fn lemma_head_pattern_lookup(head: HeadView, f: FieldView)
    ensures
        head_pattern(head, f) matches Some(p) ==> head.contains((f, p)),
        head_pattern(head, f) is None ==> forall|i: int| 0 <= i < head.len() ==> (#[trigger] head[i]).0 != f,
{
    let names = occurrence_names(head);
    names.index_of_first_ensures(f);
    match names.index_of_first(f) {
        Some(i) => { assert(head[i] == (f, head[i].1)); }
        None => {
            assert forall|i: int| 0 <= i < head.len() implies (#[trigger] head[i]).0 != f by {
                assert(names[i] == head[i].0);
            }
        }
    }
}

pub proof fn lemma_head_pattern_at(head: HeadView, i: int)
    requires head_scoped(head), 0 <= i < head.len(),
    ensures head_pattern(head, head[i].0) == Some(head[i].1),
{
    let names = occurrence_names(head);
    let f = head[i].0;
    assert(names[i] == f);
    names.index_of_first_ensures(f);
    let j = names.index_of_first(f).unwrap();
    assert(names[j] == head[j].0);
    assert(i == j);
}

pub proof fn lemma_test_occurrences(source: TestView)
    ensures test_occurrences(source) == match source {
        TestView::True | TestView::False => Seq::empty(),
        TestView::Atom { pattern, .. } => seq![(pattern.field, pattern.pattern)],
        TestView::And(xs) | TestView::Or(xs) => xs.map_values(|t: TestView| test_occurrences(t)).flatten(),
    },
{
    if let TestView::And(xs) | TestView::Or(xs) = source {
        assert(test_child_occurrences(xs) =~= xs.map_values(|t: TestView| test_occurrences(t)));
    }
}

pub proof fn lemma_regex_occurrences(source: RegexView)
    ensures regex_occurrences(source) == match source {
        RegexView::Empty | RegexView::All | RegexView::Epsilon => Seq::empty(),
        RegexView::Test(test) => test_occurrences(test),
        RegexView::Star(child) | RegexView::Not(child) => regex_occurrences(*child),
        RegexView::Union(xs) | RegexView::Concat(xs) | RegexView::Intersect(xs) =>
            xs.map_values(|r: RegexView| regex_occurrences(r)).flatten(),
    },
{
    if let RegexView::Union(xs) | RegexView::Concat(xs) | RegexView::Intersect(xs) = source {
        assert(regex_child_occurrences(xs) =~= xs.map_values(|r: RegexView| regex_occurrences(r)));
    }
}

/// A traversal of a list visits precisely the occurrences in its children.
pub proof fn lemma_flatten_contains<T>(parts: Seq<Seq<T>>, x: T)
    ensures parts.flatten().contains(x) <==> exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(x),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let rest = parts.drop_first();
        lemma_flatten_contains(rest, x);
        assert(parts.flatten() == parts[0] + rest.flatten());
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(parts[0], rest.flatten(), x);
        if rest.flatten().contains(x) {
            let j = choose|j: int| 0 <= j < rest.len() && (#[trigger] rest[j]).contains(x);
            assert(parts[j+1] == rest[j]);
        }
        if exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(x) {
            let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(x);
            if i > 0 { assert(rest[i-1] == parts[i]); }
        }
    }
}

pub proof fn lemma_occurrence_constant(rows: HeadView, f: FieldView, v: ValueView)
    ensures occurrence_constants(rows).contains((f,v)) <==> rows.contains((f,PatternView::Constant(v))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.drop_last();
        lemma_occurrence_constant(rest, f, v);
        assert(rest.push(rows.last()) =~= rows);
        vstd::seq_lib::lemma_seq_contains_after_push(rest, rows.last(), (f, PatternView::Constant(v)));
        match rows.last().1 {
            PatternView::Constant(value) => {
                assert(occurrence_constants(rows) == occurrence_constants(rest) + seq![(rows.last().0,value)]);
                vstd::seq_lib::lemma_seq_concat_contains_all_elements(occurrence_constants(rest),
                    seq![(rows.last().0,value)], (f,v));
                let singleton = seq![(rows.last().0,value)];
                assert(singleton[0] == (rows.last().0,value));
                assert(singleton.contains((f,v)) <==> (rows.last().0,value) == (f,v));
            }
            PatternView::Variable(_) => { assert(occurrence_constants(rows) == occurrence_constants(rest)); }
        }
    } else { assert(occurrence_constants(rows).len() == 0); }
}

pub proof fn lemma_rule_field_bound(rule: RuleView, registered: Seq<FieldView>)
    requires forall|i: int| 0 <= i < rule_occurrences(rule).len() ==>
        registered.contains((#[trigger] rule_occurrences(rule)[i]).0),
    ensures rule_fields(rule).len() <= registered.len(),
{
    let names = occurrence_names(rule_occurrences(rule));
    names.to_set_ensures();
    registered.to_set_ensures();
    assert forall|f: FieldView| names.to_set().contains(f) implies registered.to_set().contains(f) by {
        let i = names.index_of(f);
        assert(names[i] == rule_occurrences(rule)[i].0);
    }
    vstd::set_lib::lemma_len_subset(names.to_set(), registered.to_set());
    registered.lemma_cardinality_of_set();
}

pub proof fn lemma_occurrence_type(rule: RuleView, i: int)
    requires rule_consistently_typed(rule), 0 <= i < rule_occurrences(rule).len(),
    ensures rule_occurrences(rule)[i].1 matches PatternView::Constant(v) ==>
        rule_ty(rule).contains_key(rule_occurrences(rule)[i].0)
        && rule_ty(rule)[rule_occurrences(rule)[i].0] == value_ty(v),
{
    let rows = rule_occurrences(rule);
    let f = rows[i].0;
    if let PatternView::Constant(v) = rows[i].1 {
        let cs = rule_constants(rule);
        let names = occurrence_names(cs);
        lemma_occurrence_constant(rows, f, v);
        assert(rows.contains((f,PatternView::Constant(v))));
        let k = cs.index_of((f,v));
        assert(cs[k] == (f,v));
        assert(names[k] == f);
        let j = names.index_of(f);
        assert(cs[j].0 == f);
        names.to_set_ensures();
    }
}

pub proof fn lemma_rule_types(rule: RuleView, g: TyMap)
    requires forall|i: int| 0 <= i < rule_occurrences(rule).len() ==>
        ((#[trigger] rule_occurrences(rule)[i]).1 matches PatternView::Constant(v) ==>
        g.contains_key(rule_occurrences(rule)[i].0) && g[rule_occurrences(rule)[i].0] == value_ty(v)),
    ensures rule_consistently_typed(rule), ty_le(rule_ty(rule), g),
{
    let cs = rule_constants(rule);
    let rows = rule_occurrences(rule);
    assert forall|k: int| 0 <= k < cs.len() implies g.contains_key((#[trigger] cs[k]).0)
        && g[cs[k].0] == value_ty(cs[k].1) by {
        let (f, v) = cs[k];
        lemma_occurrence_constant(rows, f, v);
        assert(cs.contains((f,v)));
        let i = rows.index_of((f,PatternView::Constant(v)));
        assert(rows[i] == (f,PatternView::Constant(v)));
    }
    let names = occurrence_names(cs);
    names.to_set_ensures();
    assert forall|f: FieldView| #[trigger] rule_ty(rule).contains_key(f) implies
        g.contains_key(f) && g[f] == rule_ty(rule)[f] by {
        let i = names.index_of(f);
        assert(names.contains(f));
        assert(cs[i].0 == f);
    }
}

/// A shared store can impose more types than the history and its rules alone.
/// Compatibility is also necessary precisely when the supplied environment is their LUB.
pub proof fn lemma_well_typed_extension(rules: Seq<RuleView>, h: Seq<RecordView>, q: RecordView, g: TyMap)
    requires upper_bound(retained_types(rules, h), g),
        forall|i: int| 0 <= i < rules.len() ==> rule_consistently_typed(#[trigger] rules[i]),
    ensures
        compatible(g, record_ty(q)) ==> well_typed(rules, h, q),
        (forall|b: TyMap| #[trigger] upper_bound(retained_types(rules, h), b) ==> ty_le(g,b))
            ==> (well_typed(rules,h,q) ==> compatible(g,record_ty(q))),
{
    broadcast use {vstd::map::group_map_lemmas, vstd::set::group_set_lemmas};
    let ts = retained_types(rules, h);
    let qt = record_ty(q);
    let all = ts + seq![qt];
    if compatible(g, qt) {
        let b = join(g, qt);
        assert forall|i: int| 0 <= i < all.len() implies ty_le(#[trigger] all[i], b) by {
            if i < ts.len() {
                assert(all[i] == ts[i]);
                assert(ty_le(ts[i],g));
            } else { assert(all[i] == qt); }
        }
        assert(upper_bound(all, b));
    }
    if well_typed(rules,h,q) && (forall|b: TyMap| #[trigger] upper_bound(ts,b) ==> ty_le(g,b)) {
        let b = choose|b: TyMap| upper_bound(all,b);
        assert forall|i: int| 0 <= i < ts.len() implies ty_le(#[trigger] ts[i], b) by {
            assert(all[i] == ts[i]);
        }
        assert(upper_bound(ts,b));
        assert(all[ts.len() as int] == qt);
        assert(ty_le(qt,b));
    }
}

/// The real scope bodies preserve declarations and reject a cross-coordinate use.
pub fn scope_client<'a>(name: &'a str, arity: usize, first: Component, second: Component)
    -> (result: Result<Component, crate::errors::CompileError>)
    requires 1 <= arity <= history_syntax::MAX_ARITY,
        first.0 < arity, second.0 < arity, first != second,
    ensures result == Ok(first),
{
    let mut scope = crate::scope::VariableScope::new(arity);
    let bound = scope.bind(first, name);
    proof! {
        assert(bound is Ok);
        let witness = first.0 as int;
        assert(Component(witness as u8) == first);
        assert(scope.has_name(Component(witness as u8), name@));
        assert(0 <= witness < scope.arity_spec() && witness != second.0);
        assert(scope.conflicts(second, name@));
    }
    let conflict = scope.bind(second, name);
    proof! { assert(conflict matches Err(crate::errors::CompileError::VariableFieldConflict { .. })); }
    let unbound = scope.resolve(second, name);
    proof! { assert(unbound matches Err(crate::errors::CompileError::UnboundVariable { .. })); }
    scope.resolve(first, name)
}

}

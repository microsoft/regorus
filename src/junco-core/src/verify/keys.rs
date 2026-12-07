//! Hash-table key laws used by the numeric search.

use crate::spec::hypotheses::key_laws;
use history_syntax::KeyHash;
use vstd::prelude::*;

macro_rules! primitive_key_laws {
    ($($lemma:ident: $t:ty),+ $(,)?) => {$(
        verus! {
            pub proof fn $lemma()
                ensures key_laws::<$t>(),
            {}
        }
    )+};
}

primitive_key_laws!(
    lemma_key_laws_bool: bool,
    lemma_key_laws_u8: u8,
    lemma_key_laws_u16: u16,
    lemma_key_laws_u32: u32,
    lemma_key_laws_u64: u64,
    lemma_key_laws_usize: usize,
);

verus! {
pub proof fn lemma_key_laws_value()
    ensures key_laws::<history_syntax::Value>(),
        forall|a: history_syntax::Value, b: history_syntax::Value|
            #[trigger] vstd::std_specs::cmp::PartialEqSpec::eq_spec(&a, &b) == (a@ == b@),
{}

pub proof fn lemma_key_laws_pair<A: Eq + KeyHash, B: Eq + KeyHash>()
    requires key_laws::<A>(), key_laws::<B>(),
    ensures key_laws::<(A, B)>(),
{}
}

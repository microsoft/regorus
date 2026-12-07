use crate::graph::{allocation, arena};
use alloc::vec::Vec;
use bumpus::SliceArena;
use hashconsius::index::Buckets;
use junco_core::errors::HistoryError;
use junco_core::limits::MAX_DOMAIN_BYTES;
use junco_core::observation::ObservationWorld;
use vstd::prelude::*;

verus! {

/// One process-lifetime chunk per coordinate in the arity singleton. Slots are local;
/// the corresponding IDs come from the shared numeric issuance authority.
pub(super) struct ByteInterner {
    bytes: SliceArena<u8>,
    ids: Vec<u64>,
    index: Buckets,
}

impl View for ByteInterner {
    type V = Map<Seq<u8>, nat>;
    closed spec fn view(&self) -> Self::V {
        Map::new(self.bytes@.to_set(), |path: Seq<u8>| self.ids@[self.bytes@.index_of(path)] as nat)
    }
}

// Like Vec::with_capacity in singleton installation, startup allocation failure is fatal.
#[verifier::external_body]
fn domain_arena() -> (a: SliceArena<u8>)
    ensures a@ == Seq::<Seq<u8>>::empty(),
{
    SliceArena::with_capacity(MAX_DOMAIN_BYTES).expect("domain arena allocation")
}

// Use native slice equality (memcmp) inside a matching hash bucket.
#[verifier::external_body]
fn bytes_equal(left: &[u8], right: &[u8]) -> (r: bool)
    ensures r == (left@ == right@),
{ left == right }

impl ByteInterner {
    pub(super) closed spec fn hash_prefix(bytes: Seq<u8>, n: nat) -> u64
        recommends n <= bytes.len(),
        decreases n,
    {
        if n == 0 { bytes.len() as u64 }
        else { hashconsius::spec_mix(Self::hash_prefix(bytes, (n - 1) as nat), bytes[n - 1] as u64) }
    }

    spec fn hashes(&self) -> Seq<u64> {
        self.bytes@.map_values(|bytes: Seq<u8>| Self::hash_prefix(bytes, bytes.len()))
    }

    pub(super) closed spec fn wf(&self) -> bool {
        self.ids@.len() == self.bytes@.len() && self.bytes@.no_duplicates()
            && self.index.inv(self.hashes())
    }

    pub(super) fn new() -> (r: Self)
        ensures r.wf(), r@ == Map::<Seq<u8>, nat>::empty(),
    {
        let r = Self { bytes: domain_arena(), ids: Vec::new(), index: Buckets::new(64) };
        proof {
            assert(r.hashes() =~= Seq::<u64>::empty());
            r.bytes@.to_set_ensures();
            assert(r@ =~= Map::<Seq<u8>, nat>::empty());
        }
        r
    }

    pub(super) fn hash(bytes: &[u8]) -> (h: u64)
        ensures h == Self::hash_prefix(bytes@, bytes@.len()),
    {
        let mut h = bytes.len() as u64;
        let mut i = 0;
        while i < bytes.len()
            invariant i <= bytes.len(), h == Self::hash_prefix(bytes@, i as nat),
            decreases bytes.len() - i,
        {
            h = hashconsius::mix(h, bytes[i] as u64);
            i += 1;
        }
        h
    }

    pub(super) fn lookup(&self, path: &[u8], hash: u64) -> (r: Option<u64>)
        requires self.wf(), hash == Self::hash_prefix(path@, path@.len()),
        ensures match r {
            Some(id) => self@.contains_key(path@) && self@[path@] == id as nat,
            None => !self@.contains_key(path@),
        },
    {
        proof {
            self.index.lemma_nonempty(self.hashes());
            self.bytes@.to_set_ensures();
        }
        let bucket = self.index.bucket(hash);
        let mut j = 0;
        while j < bucket.len()
            invariant
                self.wf(), hash == Self::hash_prefix(path@, path@.len()), self.index.nb() > 0,
                bucket@ == self.index.bucket_of(hash), j <= bucket@.len(),
                forall|k: int| 0 <= k < j ==> (#[trigger] bucket@[k].1 < self.bytes@.len()
                    && !(bucket@[k].0 == hash && self.bytes@[bucket@[k].1 as int] == path@)),
            decreases bucket@.len() - j,
        {
            let (h, slot) = bucket[j];
            proof { self.index.lemma_sound(self.hashes(), hash, j as int); }
            if h == hash {
                let bytes = self.bytes.get(slot).unwrap();
                if bytes_equal(bytes, path) {
                    proof {
                        self.bytes@.to_set_ensures();
                        assert(self.bytes@.contains(path@));
                        assert(self.bytes@.index_of(path@) == slot);
                    }
                    return Some(self.ids[slot]);
                }
            }
            j += 1;
        }
        proof {
            if self.bytes@.contains(path@) {
                let slot = self.bytes@.index_of(path@);
                vstd::std_specs::vec::axiom_spec_len(&self.ids);
                assert(0 <= slot < self.ids@.len() <= usize::MAX);
                assert(self.hashes()[slot] == hash);
                self.index.lemma_complete(self.hashes(), slot);
                let k = bucket@.lemma_contains_to_index((hash, slot as usize));
                assert(bucket@[k] == (hash, slot as usize));
                assert(k < j && self.bytes@[bucket@[k].1 as int] == path@);
                assert(false);
            }
            self.bytes@.to_set_ensures();
        }
        None
    }

    pub(super) fn insert(&mut self, path: &[u8], hash: u64, id: u64, world: &mut ObservationWorld)
        -> (r: Result<(), HistoryError>)
        requires old(self).wf(), !old(self)@.contains_key(path@),
            hash == Self::hash_prefix(path@, path@.len()),
        ensures final(self).wf(),
            r is Ok ==> final(self)@ == old(self)@.insert(path@, id as nat),
            r matches Err(e) ==> final(self)@ == old(self)@ && junco_core::spec::semantics::resource_error(e),
    {
        let ghost before = *self;
        let ghost hashes = self.hashes();
        allocation(world.try_reserve_vec(&mut self.ids, 1))?;
        let slot = arena(self.bytes.try_push(path))?;
        self.ids.push(id);
        proof {
            assert(self.hashes() =~= hashes.push(hash));
            vstd::std_specs::vec::axiom_spec_len(&self.ids);
        }
        self.index.insert(hash, slot, Ghost(hashes));
        proof {
            let old_keys = before.bytes@;
            let keys = self.bytes@;
            old_keys.to_set_ensures();
            keys.to_set_ensures();
            assert(keys.no_duplicates());
            old_keys.lemma_push_to_set_commute(path@);
            assert forall|p: Seq<u8>| #[trigger] self@.contains_key(p) implies
                self@[p] == before@.insert(path@, id as nat)[p] by {
                let new_slot = keys.index_of(p);
                if p == path@ {
                    assert(keys[slot as int] == p);
                    assert(new_slot == slot);
                } else {
                    let old_slot = old_keys.index_of(p);
                    assert(keys[old_slot] == p);
                    assert(new_slot == old_slot);
                }
            }
            assert(self@ =~= before@.insert(path@, id as nat));
        }
        Ok(())
    }
}
} // verus!

impl core::fmt::Debug for ByteInterner {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ByteInterner")
            .field("len", &self.ids.len())
            .finish_non_exhaustive()
    }
}

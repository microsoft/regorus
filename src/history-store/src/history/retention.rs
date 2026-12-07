//! Account owned record payloads; evict only after a fallible append has committed.

use super::History;
#[cfg(verus_keep_ghost)]
use super::{StoredHistory, verify::*};
use crate::store::Event;
use alloc::string::String;
use alloc::vec::Vec;
use core::mem::size_of;
use history_syntax::{Record, Value};
use junco_core::errors::HistoryError;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

fn record_bytes(row: &Record) -> usize {
    let fields = row.fields();
    let mut bytes = size_of::<Event>().saturating_add(size_of::<Record>())
        .saturating_add(fields.len().saturating_mul(size_of::<(String, Value)>()));
    let mut i = 0;
    while i < fields.len()
        invariant i <= fields.len(),
        decreases fields.len() - i,
    {
        let (name, value) = &fields[i];
        bytes = bytes.saturating_add(name.as_str().len());
        if let Value::Str(s) = value {
            bytes = bytes.saturating_add(s.as_str().len());
        }
        i += 1;
    }
    bytes
}

fn range_bytes(rows: &[Record], mut start: usize, end: usize) -> usize
    requires end <= rows.len(),
{
    let mut bytes: usize = 0;
    while start < end
        invariant end <= rows.len(),
        decreases end - start,
    {
        bytes = bytes.saturating_add(record_bytes(&rows[start]));
        start += 1;
    }
    bytes
}

// vstd has no Vec::drain specification; dropping its iterator removes exactly this prefix.
#[verifier::external_body]
fn drain_prefix<T>(rows: &mut Vec<T>, count: usize)
    requires count <= old(rows)@.len(),
    ensures final(rows)@ == old(rows)@.skip(count as int),
{
    drop(rows.drain(..count));
}

impl History {
    pub(super) fn prepare_append(&self, event: &Record) -> (result: Result<(usize, usize, usize), HistoryError>)
        ensures result matches Ok((_, k, _)) ==> k <= self.events@.len()
            && (self.store.config().mlimit is None ==> k == 0)
            && (k > 0 ==> self.numeric.revision < u64::MAX && self.numeric.evicted + k <= usize::MAX),
            result is Err ==> result == Err(HistoryError::RevisionExhausted),
    {
        let incoming = record_bytes(event);
        let Some(budget) = self.store.limits.history_budget() else { return Ok((incoming, 0, 0)); };
        let used = self.store.history_bytes();
        if used.saturating_add(incoming) <= budget { return Ok((incoming, 0, 0)); }

        // Hysteresis amortizes the suffix move; neither siblings nor the incoming row are evictable.
        let target = budget / 4 * 3 + budget % 4 * 3 / 4;
        let mut k = 0;
        let mut remaining = used;
        while k < self.events.len() && (remaining > target || remaining.saturating_add(incoming) > budget)
            invariant k <= self.events@.len(),
            decreases self.events@.len() - k,
        {
            remaining = remaining.saturating_sub(record_bytes(&self.events[k]));
            k += 1;
        }
        if k != 0 && (self.numeric.revision == u64::MAX || self.numeric.evicted.checked_add(k).is_none()) {
            return Err(HistoryError::RevisionExhausted);
        }
        Ok((incoming, k, used.saturating_sub(remaining)))
    }

    pub(super) fn commit_retention(&mut self, incoming: usize, count: usize, freed: usize)
        requires history_wf(*old(self)), count < old(self).events@.len(),
            count > 0 ==> old(self).numeric.revision < u64::MAX && old(self).numeric.evicted + count <= usize::MAX,
        ensures history_wf(*final(self)), owner_frame(*old(self), *final(self)),
            history_transaction(*final(self)) == history_transaction(*old(self)),
            final(self).events@ == old(self).events@.skip(count as int),
            final(self).numeric.events@ == old(self).numeric.events@.skip(count as int),
            final(self).numeric.evicted == old(self).numeric.evicted + count,
            final(self).numeric.revision == old(self).numeric.revision + (if count > 0 { 1int } else { 0int }),
    {
        let ghost before = *self;
        if count > 0 {
            drain_prefix(&mut self.events, count);
            drain_prefix(&mut self.numeric.events, count);
            self.numeric.evicted += count;
            self.numeric.revision += 1;
            proof {
                reveal(<StoredHistory as View>::view);
                assert(self.numeric@.events =~= before.numeric@.events.skip(count as int));
                assert(junco_core::verify::history_specs::history_mutation(before.numeric@, self.numeric@));
                assert forall|i: int| 0 <= i < self.events@.len() implies
                    committed_row(history_snapshot(*self), self.events@[i], self.numeric.events@[i]) by {
                    assert(committed_row(history_snapshot(before), before.events@[count + i],
                        before.numeric.events@[count + i]));
                }
                self.lifecycle.borrow_mut().advance(self.numeric@);
            }
        } else {
            proof {
                assert(self.events@.skip(0) =~= self.events@);
                assert(self.numeric.events@.skip(0) =~= self.numeric.events@);
            }
        }
        // Publish the net change once, so other appends never observe a temporary undercharge.
        if incoming >= freed {
            let growth = incoming - freed;
            self.bytes = self.bytes.saturating_add(growth);
            self.store.limits.history.add(growth);
        } else {
            let shrink = freed - incoming;
            self.bytes = self.bytes.saturating_sub(shrink);
            self.store.limits.history.sub(shrink);
        }
    }

    pub(super) fn uncharge_tail(&mut self, len: usize)
        ensures final(self).events@ == old(self).events@, final(self).numeric == old(self).numeric,
            final(self).store == old(self).store, final(self).transaction@ == old(self).transaction@,
            final(self).lifecycle@ == old(self).lifecycle@, final(self).registration@ == old(self).registration@,
            final(self).global_registration@ == old(self).global_registration@,
    {
        let freed = if len == 0 { self.bytes } else { range_bytes(&self.events, len, self.events.len()) };
        self.store.limits.history.sub(freed);
        self.bytes = self.bytes.saturating_sub(freed);
    }

    pub(super) fn charge_clone(&self) {
        self.store.limits.history.add(self.bytes);
    }
}
} // verus!

#[verus_verify(external)]
impl Drop for History {
    fn drop(&mut self) {
        self.store.limits.history.sub(self.bytes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{Store, StoreLimits};
    use alloc::sync::Arc;

    #[test]
    fn payload_counts_utf8_bytes_not_characters() {
        let row = Record::new([("é", Value::str("世界"))]);
        let expected =
            size_of::<Event>() + size_of::<Record>() + size_of::<(String, Value)>() + 2 + 6;
        let store = Arc::new(
            Store::with_limits(
                1,
                StoreLimits {
                    mlimit: Some(2 * expected),
                    rlimit: None,
                },
            )
            .unwrap(),
        );
        let mut history = History::from_events(store.clone(), [row]).unwrap();
        assert_eq!(store.history_bytes(), expected);
        history.truncate(0).unwrap();
        assert_eq!(store.history_bytes(), 0);
    }
}

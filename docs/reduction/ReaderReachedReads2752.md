# Physical reads on two reached payments

W21.136 transcribes the strict read comparison of NonceReadout2752
and NonceUpperMarks2752 at e7c45c1e7. The intended conclusion is

~~~lean
theorem Receipt.Shared.compareReads (same : l.Shared r)
    (reads : l.PhysicalReads r) : l.Comparisons r

theorem reachedComparisonsOfReads (reads : s.ReachedReads D) :
    s.ReachedComparisons D
~~~

Keep the two Reached proofs and the common ticket in the producer.
The producer is asked only for paired physical observations at these
payments. In particular it does not range over every fitted trial or
every covered target. Apply At.shared and unfold Paid.rowIndex to get
the same owner row from the common word and place. The place also
identifies the profile and hence all cursor boundaries. At each actual
first state use Traced and Search.tag for the hit and Search.selected
for the completed upper callback. Keep the entry and the actual search
for the physical comparison. An existential for each call separately
does not give a common answer.

* At indices 1 and 4 through 47 use the three words at PackValue.addr
  and offsets 8 and 16. Concatenate in reverse order and take toNat.
  At the upper indices use callbackPairAt on the two actual first
  states, with the common completion answer and selected words.
  Apply selected_record and KeptHead.fixedMark on both sides. For
  ht0, ht1, ht2 subtract respectively 69, 91, 112 to get indices
  below 22, 21, 22. This uses the retained prior in each receipt.
* At the two tips take the half sibling of x17, then separately
  the quarter sibling of the chosen half. At each compare the words
  at 24, 32 and 40 relative to its own pointer. Expand record and
  apply bytes. Use getWord32 at the chosen quarter plus 48 for ring.
  For the bank use equality of actual callback answers, then compare
  the three words at each winningMark for that answer. Expand
  lowerValue. No equality between this answer and the ticket is used.
* Apply HeadTrail.four to the three lower nonce and label comparisons
  in ascending wire order and the top nonce and label comparison.
  Take toNat and divide labels by the common newCT at each index.
* For each sibling index use PathWire.cover at the left profile.
  The same local index witnesses Earlier.Source on the right because
  profile, count and start agree. Use Retained.source twice with the
  top, lower or owner pair of limbs read on each side, then apply
  HT3.value to the common pair. The owner pairs are observed at v,
  and the earlier witness ends at i. No equality of pointers or of
  the whole machines is needed.

These observations are still physical hypotheses. Replacing a read
by its address is invalid even for a single word, since two memories
can store zero and one at the same address. The reduction introduces
no assumption about a future event or a right trial outside the two
reached payments.

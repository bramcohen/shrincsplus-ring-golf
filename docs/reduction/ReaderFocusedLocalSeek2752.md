# The complete LocalSeek witness for the focused reset

The existing focusedEntry chooses from PostSeek, which specifies the synthetic
metadata, carry, zero inputs and high frame. LocalSeek also requires all count
cells, join headers, fresh counters, and every label triple in the live range.
The synthetic fixed boot executes Counts.run, which certifies the two main count
tables. The established allCounts.from_rows additionally uses Narrow.Done to
certify its narrow row. A half-decoder table alone cannot supply this fact.

Use one strengthened post-seek existence proof for the focused entry:

1. Extend the fixed boot's witness by continuing the same Counts.run state
   through Signer.Narrow.run. Its tables preserve the HT0 count table, so
   HalfDecode.from_counts applies to the post-narrow HT0 table. Its frame above
   0x40000 composes with Counts.Done.frame. The same state satisfies
   HasCounts by allCounts.from_rows with the identity frame.
2. Retain HasCounts at the primed metadata source S. The proof of normTable
   already shows equality of the count-memory words under ownerStart.
   Generalize that preservation argument to CountCell using CountCell.bounds
   (0x10000 through 0x3ffff). The three install writes, the paid argument writes
   and the attached decoder's writes are outside this interval. Apply
   allCounts.preserve again along SearchStart.storage on this interval.
3. In the proof of seekInstalled use the same dispatchInstalled execution that
   produces Installation. Counters.dispatchFacts applied to that run yields
   the fresh credit and installed headers. Counters.dispatchPad applied to its
   Dispatched witness yields the zero pad. Return these facts with Installation
   for that very state. The existing seek theorem can project its original
   conclusion. Pass the new facts through Synthetic.seek, along with the
   per-triple label clearing. For every i < 8 * height.count, Row2.dst_nat and
   height.count ≤ 64 put the label address and its following two lanes inside
   [0x44000,0x48000). The wipe and KeptCopy.labels make all three words zero.
4. Source field 0 of normFields is the place's first digit and is stored at
   4328. Convert it to the tag value with the finite bound on that digit.
   SearchStart.ready.fields preserves it and the position at 4320. The existing
   carry proof supplies the target. Together with the same SearchStart,
   fresh counters, counts, headers and label triples this yields LocalSeek.
5. Pick the draw-independent entry from the joint existence of PostSeek and
   LocalSeek. Its PostSeek projection retains the previous focusedEntry_spec
   API. The LocalSeek projection can rewrite the target from c.val to the
   paid HT0 result when the paid carry agrees. This changes the witness used in
   the definition of focusedEntry. An independently chosen isolatedStart
   cannot be identified with the old focusedEntry by either specification.

All steps concern the same selected state. No relation between hashes or
ring replies is needed to establish the reset facts.

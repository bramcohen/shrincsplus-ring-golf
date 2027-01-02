# The scan packet is unread at each canonical live cut

Use the concrete keyed data `treeK` and `markK`. The installed
bank and history induction already obtains the exact raw query
lists at the first cut and across each successful transition to a
next live cut. Carry the scan packet history on those same lists.

At the first live cut, the raw list is the call list of
`startup`. The returned top witness supplies an exact stopped
path to the first scan PC. The clock argument in
`canonical_initial_data` proves that this is cut zero. Every
startup packet is common, and common packets have first word
different from 3. This proves the entry classification, including
the seed packet.

At a skip edge to a next live cut, the exact raw suffix is the
singleton scan packet of the old cut. The induction for the bank
already establishes that the rest of the path is ordinary and
that its endpoint is the first eligible next cut.

At a paid edge to a next live cut, the exact raw suffix is the
same scan packet followed by the paid path's query list.
`canonical_data_paid` identifies the endpoint on the raw clock.
The paid path's `visits` proof assigns a `permitted` row to
each suffix packet. By definition each such packet has first
word different from 3. The root offer and the callback are part
of that path, so both get the same classification.

For the induction, record that each packet read before cut (i)
is either the seed, a nonmessage packet, or
`SaltWire.stream` at an ordinal (k<i) with the same seed
reply. At a live cut (i+1), its predecessor is live by
`segmentLive`. Reuse the existing bank and history transport to
obtain either the skip or paid suffix. Apply
`beforeScanList_step` after rewriting the exact scan packet by
`scanQuery_eq_stream`. At zero use the startup classification
directly. The induction is only over reached live predecessors.

A live ready witness provides (i<2^{25}). Therefore
`scan_not_mem_before` excludes the (i)-th scan packet from the
raw prefix. This proves the live-witness unread statement for the
concrete keyed tables. It does not assume the global
`StepGap` at later inactive cuts, and it does not assert the
unread statement for arbitrary witness functions `tree0` and
`mark0`.

Keep the old bank and history interfaces as projections if a
caller does not need query order. The fresh-cut invariance can
take the proved local unread property directly. An older
interface that accepts `EntryGap` and `StepGap` can remain as
a wrapper by applying `hunread_of_gaps`.

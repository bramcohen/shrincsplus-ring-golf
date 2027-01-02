# Count the exact tree queries by installed record growth

For a lower-tree heap `H`, sum the lengths of frames `2` through
`count(l)-1`. Weight an internal frame by one and a tip frame by the
number of tip queries for that layer: one at HT0, two at HT1 or HT2.
Call this weighted sum `W(H)`. The number is zero on the initial empty
heap. It measures the requests represented by the records themselves,
without requiring distinct payloads or distinct physical requests.

A tip writes one record and issues exactly its frame's tip weight in
queries. An accepted nonroot join emits one query and appends one
internal record. Either insertion may amend a link or a flag, which
does not change any record count. All seek, row and resume operations
have empty query lists and do not change record counts. The sole
unrecorded request is a refused root-child join. It emits one query,
keeps the heap, and stops at active frame 2 or 3. Thus at each realized
phase step, either the exact growth of `W` equals the request-list length,
or there is one extra request and the successor is that nonroot stop.

Over a native seek prefix with no intermediate stop, telescope the
step identities. Every step other than the last has zero extra charge,
since its successor still runs. The resulting list length plus `W` of
the start is `W` of the end plus an extra term at most one. The extra
term is zero for an open search prefix and for a seek ending at the
root. This applies to the exact deterministic trail realized by the
physical seek, with no assumption about collision probabilities.

For a run recorded by the offer receipts, add one for each callback.
The declined callback continues with the same logical heap, so the
weighted growth telescopes across rounds. Only a terminal missed seek
can have the additional unrecorded request. In particular, a run that
ends at an accepted offer has total search charge exactly the weighted
record count of its final heap, minus its initial weighted count, plus
the number of offers. After adding the fixed builder count this is the
exact compression charge from the one-block tape lemma. Bounding the
weighted heap count by the ideal `WShape` still requires identifying
the installed consumption of each frame with the ideal demand clock.

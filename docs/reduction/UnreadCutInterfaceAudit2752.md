# CERT.3.2.7.U unread-cut interface audit

**SOUND conditional on the two image gaps** at
`b8c7e4d29be28411c27c6d51d0a430760724c97e`.
The exact declaration is
`Alias29.U2752.LogCap.Price.hunread_of_gaps` in
`SignLogCapMomentUnread2752`. It assumes `EntryGap`,
`StepGap` and a live witness at the queried cut.
Its conclusion is that the scan query of this cut is absent
from the signer calls through `cutT` on that sample.

The entry gap classifies every initial call as the seed or
a packet outside the scan tag. The transition gap only
needs a membership disjunction: a call through the new cut
was already present, is the seed, has a non-scan tag, or is
the query of the intervening scan. The induction on cut
index retains all old allowable calls and adds that one
earlier scan. It does not assume that the call list contains
unique queries or that every step has a next cut. The
live witness yields a recorded cut time n and the bound
i < 2^25. On that range the fixed-seed stream is injective.
The current query is neither an earlier stream query nor
a seed or non-scan query, by the stream tag and seed
lemmas. This closes the conditional conclusion exactly.

The consumer `cut_hinv` needs this lemma only at tables
with the stated live witness. For the reverse direction
it gets a live witness on the updated table from the
same transcript-class equality, then restores the old reply
there. No global dead-cut unread hypothesis is needed.
The separate keygen unread condition remains explicit
in `cut_hinv`. It concerns the keygen reads used by
the keyed class, whereas `hunread_of_gaps` classifies
signer reads only.

On the physical side, the startup trace leading to the
first scan has the right potential supplier.
`TopTravel.front_full` at the current main builds the
common-query proof for `startup` from its prefix trace,
the seed and ordinary transitions. `common` excludes
the scan tag. The capped `LogCap.startup_first` provides
the needed stopped-run trace equality once its actual
boot data and fuel are available. The missing application
is to identify that startup prefix with cut zero in the
same keyed trace. For the successor case,
`LogCap.ScanAt.call` identifies the designated scan read,
and `SignLogTarget2752.stage3` through `stage0` constrain
modeled paid-segment queries through `permitted`.
Use the evaluated path and call-list agreement before
transferring that condition to the paid span, then the
ordinary return path to the next cut. Neither source
result by itself supplies the full `StepGap` on this run.
Consequently the checklist's sole `CERT.3.2.1` edge
does not discharge either image gap.

Census 7.8.5.6 and 7.8.6. Source audit only. No VM,
axiom result or certified value change is claimed.

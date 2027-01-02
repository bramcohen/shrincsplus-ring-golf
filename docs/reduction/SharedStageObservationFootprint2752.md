# Bound a shared stage observation by an actual higher-row prefix

The reached shared class fixes the raw history through the stage start
`e n g`. To show that this observation does not contain row-labelled
queries of its current row, we only need an upper bound on its time.
We do not need to identify the scheduled first stops with exact native
arrival times.

Write `k = s.val - n` for the current row with `n ≤ s.val`. Starting at
the canonical originating cut, follow the native paid launch and the
matched A5 lower rows in order. Keep a nondecreasing sequence of times
`b₃ ≤ b₂ ≤ b₁ ≤ b₀`. On a pass, `bᵣ` is the physical entry into
row `r`, where the previous row is `r+1`. The positive permissions of
the preceding matched tape assign each such query to its actual row
number, so the raw suffix from the original cut to `bᵣ` consists of the
one message scan plus requests permitted at row numbers strictly above
`r`.

If a higher row misses, finish its actual failure write and slot/resume
path. A live successor is a `Cut` at level `j+1`. A physical reject certifies the inactive case of the same `Cut`,
as the native writer chooses rejection precisely on an inactive
successor. The bound may use that point directly. It may also extend
through the ordinary rejection to a terminal fuel with no extra queries. Set all remaining lower bounds `bᵣ` to this
same endpoint. Their prefix still contains only rows strictly above
`r`. Both a successor cut and a terminal fuel are candidates for
every remaining stop. This case does not require assuming subsequent
scheduler passes when the actual higher row failed.

The time `b_s` is a candidate for `hitAt` defining `prefTime`.
If physically entered, its `Following` witness and count tables
assemble the `StageEnd` for the previous layer with the original
scan, selector, and decoded pointer. If skipped by an earlier miss,
use its next cut or terminal witness. Thus `e 0 g ≤ b_s`.
At the inductive step `r = s.val - m > 0`, the time `b_(r-1)`
lies after `b_r` and hence after `e m g`. It is a candidate for
`StopC m`, using `sharedNext_iff_stageEnd` for a native arrival
or using `readyC_iff` or terminal status for an early stop.
By `Chain.firstAfter_min`, `e (m+1) g ≤ b_(r-1)`. In particular,
`e n g ≤ b_k`.

The global raw query list at `e n g` is contained in that at `b_k`,
by `calls_execute_subset`. Split the latter list at the originating
cut. Its older prefix has the canonical historical classification.
Its later prefix consists of the message scan and the positively
permitted calls of rows strictly above `k). Therefore
`SharedRowHistory` holds at `e n g` for the originating `fsAt`
and selected place.

For `sharedStageCoords`, the remaining disjuncts are independent
of this time comparison. The installed key reads are common by
`root_calls_common`, the seed query has no row label, and the current
index query has the message tag. Apply `row_not_in_shared_history`
to the raw signing reads. Any in-domain, permitted current-row query
with `row2752 q = some (addr k p)` is therefore outside the observed
coordinate set. A common query can still be in that set. The result
only supplies unreadness of row-labelled queries, not their ordinal
labels or the conditional ordinary and defect moment bounds.

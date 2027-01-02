# Excluding Ready on a paid path through rejection

For a fixed sample let `a` be a time at which the signer is unfinished. Take
`u ≥ a` such that at `u` the signer has exited or is at the rejection PC
`0x136c`. Suppose the continuation from the state at `a`, with fuel `u - a`,
issues no requests from `Set.range (SaltWire.message entry)`. Then no unfinished
state of the signer at a time `a ≤ r ≤ u` can satisfy `readyOf`, at any index
or level.

An unfinished Ready state at `r` issues the message request
`scanQuery sub sk i x` on its thirteenth subsequent instruction. This follows
from `LogCap.call` by running its twelve ordinary preparation instructions
and then one hash step, exactly as in `liveScan_boundary`. The same local
path gives `ready_clock`: the block counts at `r` and `r + 12` agree, and the
count at `r + 13` exceeds them by one.

If `r + 13 ≤ u`, split the run at `a`. Both the whole run and the local
continuation have the same state at `r` and are unfinished there, by
`evaluated_execute_split` and the fact that charging changes neither state
nor exit. Apply `calls_execute_continue` inside the local continuation with
prefix length `r - a` and extra fuel 13. Monotonicity of the request list
then puts the message request in the local list with fuel `u - a`. This is
excluded by the premise.

If `u < r + 13`, then `u ≤ r + 12`. Either the run has exited at `u` and
its block count remains fixed, or it reaches the rejection PC unfinished
and the block count remains fixed by `runBlocks_eq_at_reject`. Thus the
block counts at `r + 12` and `r + 13` agree, contradicting `ready_clock`.
This also handles a Ready at `u` itself.

The local call premise can be discharged by concatenating the exact call
lists of the physical paid stages after the current scan. For example, any
list supported on the row regions `R` and the common region `C` satisfies
it by `noMsgR` and `noMsgC`. Start after the current scan, since that scan
itself uses the message region. Stage finishes and inter-stage handoffs
with ordinary instructions contribute an empty list. A price-only
`FixedSegment` supplies the endpoint and block budget, so the physical call
list still has to come from a trace witness.

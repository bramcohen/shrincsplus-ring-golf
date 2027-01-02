# The physical hard cap of a shared HT stage

Use the installed shared schedule `sharedNext` at a live cut
`i,j) and stratum `s`. Number the remaining stages starting
at the prefix end `e 0`. For `n < s.val`, set
`k = s.val - n`. The stage to run is HT0 for `k = 1` and
HT1 for `k = 2`. Its hard block count is
`hardBlocksHT (k-1)`, respectively 1,870,411 and 2,210,765.
The Owner stage is outside this argument.

## Establish a start or an immediate stop

At `n = 0`, the reference prefix segment supplies a `hitAt`
candidate, so the least candidate used in `prefTime` is itself
a hit. A closed run, the fuel limit, or a Cut at this time
already satisfies the new `StopC`. The next stage end is then
the current time and adds zero blocks. In the other case the
state satisfies `StageEnd` at layer `s`.

At `n > 0`, reach includes a pass at `n-1`. Since the
current stage is HT, its preceding stage is also HT. That pass
gives an open state at time `e n`, with `sharedNext (n-1)`
true. Transport this to the actual hash using
`sharedNext_iff_stageEnd`. The resulting layer is
`s.val - (n-1) - 1 = k`. Thus every non-immediate case
starts at `StageEnd` of layer `k).

## Compare with the verified row

For `k = 1`, `Following` at the preceding HT1 boundary is a
`Request` for HT0. For `k = 2`, the preceding HT2 boundary
provides a `Request` for HT1. With the original `ScanAt`,
selector and count tables included in `StageEnd`,
`req_row (lower_supply ...)` gives a fixed segment to either
`StageEnd (k-1)` or an incremented cut. The row block count is
at most the corresponding `hardBlocksHT`. The handoff itself
is ordinary.

Lift the segment at the open time `e n` via
`FixedSegment.reach_after`. It reaches a time `u ≥ e n` at
which the block increase is at most the hard cap. If `u` is
open before fuel, the stage end or the incremented cut
transports to `sharedNext n` or `readyC`. Otherwise
`¬ openC` supplies the stop. Thus in every case the actual
earliest stop `e(n+1)` is at most `u`. Monotonicity of
`runBlocks` proves that the charged stage block difference is
at most the same hard cap. This comparison needs only the
existence of a later verified endpoint, not a proof that it
is the first stop.

Exponentiating with the rate at least one and using
`ht0_hard_pow_le` or `ht1_hard_pow_le` yields the pointwise
`hardPrice k` bound. The two HT stage price splits can therefore
consume machine-derived hard bounds. Their remaining inputs are
ordinary weighted prices and the two defect masses on the actual
shared-stage cylinders.

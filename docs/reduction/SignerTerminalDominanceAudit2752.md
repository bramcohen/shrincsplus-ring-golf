# Independent audit of terminal dominance for the signer trace

RA-19, CERT.3.2.8, census 7.8.3.5. **SOUND as a source argument.**
At checklist revision `400e72a1e8` the declaration
`Alias29.U2752.LogCap.Price.dominates_7_8_3_5` is in
`SignLogCapMomentTrace2752`, which imports
`SignLogCapMomentSetup2752`. The checklist's module pointer names
the imported module.

For any submission, key, ready predicate and sample, the terminal
charge is the actual compression count. The Lean theorem concludes

```lean
actual s sk x ≤
  segmentFee (fee0 s sk ready) (stepFee s sk ready)
    (segmentLive (live0 s sk ready) (nextLive s sk ready)) (2^25) x
```

There are no proof premises. The ready predicate is arbitrary in
this result.

## Why the charge is exact

At a live cut, the count is the run compression count through
the cut time. At an absent or inactive cut, it is the whole run
count at `CYCLE_LIMIT`. Consecutive present cut times increase.
The compression count is nondecreasing in fuel: splitting at an
unfinished prefix adds a natural count, and splitting at an
already-terminal prefix leaves the count unchanged. These facts
give `Cuts.cut_mono` whenever the earlier cut is live.

Initially the segment fee is the first cut count. If the segment
has stopped, its state remains stopped and its fee stays at the
whole run count. Otherwise its fee equals the earlier cut count
and the next increment is the difference of cut counts.
Monotonicity makes the natural difference telescope without loss.
The first transition that stops gets the difference up to the
whole run count, whether the run ends, reaches the guard, or has
no further ready cut. This proves `Cuts.segment_fee` by induction.

At scan index `2^25`, the strict status guard
`i + 2^21 * j.val < 2^25` is impossible at every level. A live
segment status implies the same cut status, so the segment is
stopped by that index. Its fee is therefore
`runBlocks s sk x CYCLE_LIMIT`. `Submission.run_compressions`
identifies this with `actual s sk x`, yielding
`trace_fee_terminal` and the displayed inequality.

The bundle module differs from the pinned revision by opening
`RiscvZkvm.Rv64` and making the arguments of that
`run_compressions` rewrite explicit. The dominance statement,
trace definitions and induction are the same. The theorem has
an axiom print in both versions. This audit gives no VM or
axiom-output verdict. A price bound on the closing charge is
supplied separately by the transition laws.

# First-hit replay for the fresh signer stages

`hfresh_w_concrete` on the approved Bundle E already incorporates
neon-1's three rewrite repairs at `8e9ad14dcf65a87b022c836828d9408b256d0787`.
The remaining stopping-time issue is upstream in `StageTraceCyl`.
Its four `hstop` clauses use equality at a single time. An abstract
first-hit rule does not imply these clauses. Starting at time zero,
let two traces both be in the passing state at time two, and let just
the second trace also be in that state at time one. The first hit of
the first trace is two. The endpoint states at two agree, and the
second trace's first hit is one. This example tests the implication
from first-hit semantics and makes no assertion about a particular
installed trace pair.

## Cylinder interface

In each of the three reverse cylinder implications the proof already
replays `runAt` at every time through the reference endpoint. It also
calls `cuts_agree_of_runAt`, which gives equality of the live cut
times in its first projection. Use this projection in `hstop_scan`.
Use equality of the preceding boundary as a premise to each HT
stop clause, together with replay at every time through that stop.
For example, with `R g n := runAt s sk (m,g) n`, the HT2 clause is

```lean
hstop_ht2 : ∀ g₁ g₂, st.tScan g₂ = st.tScan g₁ →
  (∀ n ≤ (st.tHT2 g₁).val, R g₂ n = R g₁ n) →
  st.tHT2 g₂ = st.tHT2 g₁
```

Use the corresponding immediately previous stage for HT1 and HT0.
The replay prefix to each earlier stop is a restriction of the prefix
already proved through the outer fiber's last stop. Supply the newly
proved equality of each stop to `hsucc3_meas`, `hsucc2_meas` or
`hsucc1_meas` before comparing the two endpoint executions. This lets
success use both the time and execution, including the fuel limit.
The stage fibers and their full indicator equalities are unchanged.

## Bounded first hits and scan charge

For the installed signer choose `tScan g = min L (cutTime i g + 13)`,
where `L = CYCLE_LIMIT`. The minimum defines a time on every table.
On a live cut of a run terminal by `L`, `liveScan_fits_of_terminal`
gives `cutTime i g + 13 < L`. Hence `liveScan_boundary` gives the
scan query in the prefix through `tScan`, an open run at that time,
and exactly `feeAt i + 1` blocks at the boundary. Equality of the
cut times suffices to identify the two scan times even when the
minimum clamps. The footprint-covering theorem can then place the
query in the same finite domain as the stage laws.

For each stage take a pass predicate on the time and current
`Riscv.Execution`. Take a common abort predicate on the same data
and add the test `n = L` to it. Define the stage stop test to be
abort or that stage's pass. Use `Chain.stageEnd` starting from
`tScan` for the four consecutive stops. The preceding boundary is
at most `L` by induction. Time `L` is an eligible hit, so minimality
of `Chain.firstAfter` bounds the next stage end by `L`. Its lower
bound is `Chain.le_firstAfter`. These give all `StageTimes` fields.
For equal starting times and equal prefixes through a stop, supply
the fuel-limit hit to `Chain.firstAfter_eq_of_prefix`. This gives
the HT clauses above even when the chosen stop is the fuel limit.

Define success as pass and absence of abort at the chosen stop.
Since the stop test holds there, failure implies abort. That time
is the starting point and an eligible stop for each subsequent
phase. Minimality and the lower bound make all later endpoints
equal to it. Thus the three, two and one collapses required after
the first three failures come from the same invariant. At equal
times with equal executions, both predicates have the same truth
values, giving the success measurability clauses.

The installed phase report paths must still identify the first
physical stop, the correct next-level fee after failure, and the
owner-success fee. `FreshStageStops2752.md` at
`651c24443b11f94196329d3b5ada8ac28b8f25a9` describes those paths.
The generic pass and abort predicates here deliberately depend on
observable execution data. If a proof recovers typed pack data or
history at a hit, prove that fact from the installed report path
at that hit. The bounded first-hit construction supplies replay
and collapse once the tests are chosen. It does not discharge the
four joint coupling estimates or the defect bounds.

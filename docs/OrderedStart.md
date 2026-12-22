# DEEP start handoff

## Deliverable

Use `Uniform2754OrderedStartBound` in the namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical`.
Supply `p : PiecePrices`, `S : Fin 3 → ℕ → ℕ` and a proof of `StartBound S p`.
The first field is the exact start hypothesis of
[`deep_of_program`](../src/Uniform2754OrderedDeepBudget.lean).
The second gives the amount needed for each active load.

```lean
cover : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n →
  ∀ j, j < 26 → ∀ m, piece k n j m ≤ p k n j m
cost : ∀ k i, i < 98 → Active k (i+1) →
  startBill k (i+1) (p k (i+1)) ≤ (S k (i+1) : ℚ) / 2^20
```

Take `S k n = (_root_.Uniform2754.PriceBridge.Deep.schedule k.val n).start`
from [DeepTicks](../src/Uniform2754OrderedDeepTicks.lean) for the baseline.
If allowances must move, supply the new S with its sum over the three widths
and loads 1 through 98. Set unused entries to zero. Record any carrier
exceptions separately to avoid spending that reserve twice.
The owner of the amount proof combines the prices via `StartBound.join`.
Both `joinPrices` and `coarseBase` preserve the start prices for j below 26.

## Cell checks

The [allowance table](OrderedStartAllowances.csv) uses k = 0, 1, 2 for widths
16, 32, 64 and n = q. For each active load use dates j = t − 1 from 0 to 25
and Lean classes m = CSV class − 3 from 0 to 8. Each date has span 11.
The 30,186 cells in the per-cell export from
[CarrierStopCells.py](../generators/Uniform2754CarrierStopCells.py)
select 24,221 terminal quotes, 5,716 ordered quotes and 249 ties.
Grouping the booked minima reproduces every
[`exactMaxTicks` row](../data/Uniform2754ChainRepairPhysicalCarrierStop.csv).
These are candidate prices. The integer sum in
[CarrierStopTable](../src/Uniform2754CarrierStopTable.lean) leaves the
coverage inequalities open.

* Use [PhysicalBill](../src/Uniform2754ChainRepairPhysicalBill.lean)
  `tested.le` for each direct or matrix bound. Its `matrixLe` uses
  `noTriple` for m = 0 when `1 < Return.floor k j`, `roleCost` for
  remaining classes below 8 and `restCost` for class 8 on these dates.
* The prices p bound unweighted pieces. [PhysicalPool](../src/Uniform2754ChainRepairPhysicalPool.lean)
  `startBill` multiplies their class sum by `commonPrice k n` once,
  then adds one tick per date. A tick is 2⁻²⁰ μG.
* The `startCells` column totals 513,889,167 ticks. Adding 26 ticks
  on each of 129 loads gives `startWith26` totaling **513,892,521**.
  The separate 4,114,210-tick carrier exception allowance is outside these columns.

## Gap reallocation and frozen checks

The gap uses the same loads. Its reallocation leaves every start allowance
unchanged. The four frozen dates concern partial events in the gap.
They supply no bound for a complete start class.
The 516 rational aggregate checks for j = 0 through 3 in
`W5GapFirst.csv` have 4,810,337 ticks of total room, with one zero-margin
entry at (k,n,j) = (0,60,0). The input schedules and contracted sums
are in `W5GapMenus.tsv.gz` and `W5GapInputs.tsv.gz`, with replay instructions
in `W5GapScan.md` at the census snapshot `5b7f78ea6`.
Per-length tickets and later-date estimates remain separate obligations.

The original 505,569,700 gap ticks come from the compact rows.
For each load, `gapDates` sums its 26 entries in the dated plan and
`gapTail` adds two first-date charges and 24 later charges from `quote58`.
Their totals are 501,754,277 and 60,120. The revised total is **501,814,397**.
Positive `gapChange` identifies the 33 loads needing increases totaling
36,875,658 ticks. The remaining loads release 40,630,961 ticks.
This leaves 3,755,303 ticks of aggregate room before any new debits.

## CPU estimate

Target about 1,000 CPU seconds for start out of roughly 3,000 for DEEP.
This is a planning estimate. A full import here costs about 30–40 CPU
seconds per module. At ten such imports, the remaining 600–700 seconds
allow about 20–23 ms per cell including all shared certificate checks.
Time a representative batch with both quote types before expanding.

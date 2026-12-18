# Physical D1 obligations after splitting gaps

The old reference for complete and grouped-late contributions totals 1,582,594,199 ticks or 1,509.279441 μG. This amount remains conditional. The new partial estimates address a different term. Run `python3 -B Uniform2754ChainRepairPhysicalAudit.py` in the math directory to reproduce the amounts and verify their exact sums against HighSourceTable.

| Reference term | μG | Principal risk |
|---|---:|---|
| Early complete, three markers | 650.861 | Of this, 504.400 comes from depths 5–7. The physically justified prefix has to be joined to later ordered tests. |
| Early complete, four through ten | 160.526 | The same ordered join is required on many of these cells. |
| Early complete, eleven and above | 2.550 | Repeated physical owners require reuse of the same trajectory. |
| Early omitted charges | 0.019 | Carry the unretained mass of the actual chosen prefix. |
| Late, depths 27, 28, 29, 32 | 577.186 | Conditions for second covers and their marks, including overlapping histories and simultaneous prescribed positions. |
| Late, residual | 118.137 | Includes 46.034 called late extra in the high-load table. Only 0.273 is labelled gap at 27–33. |

Depth t is one-based. Lean j=t−1. There are 129 early loads with t=1…26 and 32 grouped-late endpoints with t=27…44. One endpoint, width 64 and load 77, exceeds the early ceiling of 73 and currently contributes 53 ticks. The guard against long gaps at t≤26 already appears as one tick at each eligible depth in `fullPrice`.

## New physical comparisons

- `PhysicalClasses.partition` splits each physical instance into nine disjoint classes and the incomplete residue. Starting at t=35 this residue is empty. `noTriple` eliminates triples where the earliest feasible generation exceeds one.
- `PhysicalRoles.roleCost` bounds each short class by its ordered templates, with exact owner tracks and suffix. Passing t=35 also removes all reuses regardless of size.
- `PhysicalKeys.headsCoding` assigns every physical marker to a canonical first marker. The map fixes its image and has at most two repeated indices. Only generation-ten markers can repeat an earlier boundary owner.
- `PhysicalCodes.fixedFee` and `PhysicalAlias.restCost` apply the full ordered tests to the last class. An aliased marker reuses the very same selected physical ticket. Only the number of distinct owners enters the falling factorial. The resulting exact finite expression is useful for comparison. Expanding all its terms naively would be impractical.
- `PhysicalPool.pool` takes an arbitrary early gap schedule, prices for the nine complete classes and grouped late incomplete terms. It aggregates all terms before comparing to a total, permitting tradeoffs between any two contributions. The old fixed reference imposes no separate constraint on a new schedule.

## What remains

The current early-gap physical abstraction reaches finite certificates. `Plan.Projected` requires the checked upper sheet equations, integer census and valid occupancy caps. `Weights.install` requires numerical prefix dominance, including unretained mass, and a vector or geometric ticket per retained length. The interval recurrence is a bottleneck documented separately in [the throughput note](Uniform2754ChainRepairThroughput.md).

The complete comparison still needs an efficient upper bound on the ordered tests, plus checked numbers. Replacing all ordered treatments with the cheaper dense and large treatments adds 24,034,427 μG in the archive. Even allowing an extra 500 μG and retaining the previous best price for every saved cell requires 88 different depth × marker pairs to retain ordered treatment. Depth 10, size 3 alone accounts for 5,985,243 μG of the extra cost. A proof that handles only the expensive-looking rows of the final bill will miss decisive rows.

The [orbit route](Uniform2754HighSourceOrbit.md) has a conditional join for size three through depth eight. It still needs actual producer trajectories, a conditional prefix average and a controlled suffix. A satisfactory replacement must handle sizes 4–7 and deeper rows too. Tests on a virtual continuation must respect already assigned positions and exposed rank draws of any reused owner. The [late route](high_extend_late.md) has different requirements, notably the positive split of second failures and their residuals. Those estimates have not been imported as proved inequalities.

## Merged ordered sensitivity

[PhysicalRows](Uniform2754ChainRepairPhysicalRows.csv) replaces the complete column alone. Old and new ticks are integers at scale 2²⁰ ticks per μG. Lower cost gives more room. The new total comes from floating estimates. It has no status as a Lean receipt.

| q | Reference ticks | Revised ticks | Extra room μG |
|---|---:|---:|---:|
|29–34|125,744,969|226,011,939|−95.622034|
|35–40|57,211,023|53,382,599|3.651070|
|41–45|257,621,070|9,318,715|236.799579|
|46–49|234,513,341|28,574,101|196.398964|
|50–53|139,503,462|19,081,220|114.843599|
|54–73|38,881,068|38,881,068|0|
|Total|853,474,933|375,249,642|456.071177|

The revised complete cost is 357.865946 μG. Three-marker rows at depths 5, 6 and 7 save 114.927656, 211.911759 and 94.249864 μG respectively. These gains are concentrated where the old ordered menu was unavailable or lost to a coarse alternative. The same calculation spends more at lower loads. The ledger checks each of the 129 reference sums against `allocation.complete` in HighSourceTable. The partial alternative at 501,754,277 ticks belongs to the separate gap column. Leaving pruning at 19,828 ticks and late at 729,099,438 ticks gives a conditional combined 1,606,123,185 ticks.

Use four sorted selections, permitting an earlier fractional finish of up to three owners. Pass only the width grade and owner, merging the edge and interior depths. Both rank variants omit the inner-quarter test. At loads 29–34 use the archived partial-word prefix inputs for sizes 3–10. Use sizes 3–6 at 35–45 and newly generated triples at 46–53. The simpler large and dense prices stay available at every load. From 54 onward retain those prices unchanged.

[PhysicalInner](Uniform2754ChainRepairPhysicalInner.csv) is a comparison including the inner-quarter test through 49. On the same 29–49 range removing it costs 53.065506 μG. Extending the simpler model to 50–53 gains 114.843599 μG separately. The two CSVs are alternatives. The first-prefix partial-word test at 29–34 remains in both.

### Replay from the math directory

The scratch directory should start empty. Use the existing rank files, or regenerate them with pack_rank_replay.sh in a scratch copy. The script reads the archived partial and narrow prefix tables when available. Missing narrow and partial files are built in scratch. The high-load extension compiles its size-three prefix in scratch using the same cap of 28. A fresh build of the load-46 prefix matched the original pilot byte for byte.

```sh
D=$(mktemp -d)
for bounds in 29:32 33:34 35:37 38:40 41:43 44:45 46:49 50:53; do
  BOTTOM=${bounds%:*} DROP_BIN=1 MAX_M=10 python3 -B Uniform2754ChainRepairPhysicalHybrid.py "$D" "${bounds#*:}" 4fracoldskip || break
done
python3 -B Uniform2754ChainRepairPhysicalLedger.py "$D" "$D/rows.csv"
cmp "$D/rows.csv" Uniform2754ChainRepairPhysicalRows.csv
python3 -B Uniform2754ChainRepairPhysicalForecast.py "$D" 4fracoldskip
```

For the other CSV, omit 50:53 and use the mode `4fracold` and the ledger flag `--inner`. The ledger writes a new file only. It refuses incomplete coverage or a discrepancy in any old per-load complete price. Floating model prices receive the same source-dependent multipliers and upward tick conversion as HighSourceOrbitDirect. That rounding cannot turn an unverified price into a physical inequality.

### Lean coverage and missing obligations

- PhysicalQuiet and PhysicalRemainder remove named owners from the untouched earlier segment where forced by their geometry. PhysicalSplice, PhysicalPass and PhysicalReduction split the physical source and the rest, preserving the actual tapes.
- PhysicalGreedy, PhysicalPacked and PhysicalStrategy select a sorted prefix and a fractional suffix of arbitrary depth. Equal-width alternatives are merged before charging. PhysicalSlot, PhysicalRecord and PhysicalBlock prove that a real qualifying block admits these weighted choices. Earlier selected owners remain excluded from later slots. The theorem works for any fixed menu indexed by slot and current occupancy.
- PhysicalMerged, PhysicalThird and PhysicalStored price repeated merged markers, including the factor 1/3 from age 12 and the late input for marks at time 26 or later. PhysicalWire permits fractional rather than purely existential witnesses in the old posting comparison.
- PhysicalBackward, PhysicalAdaptive and PhysicalLaneCount recover the reverse order from actual choices. The marker menu may depend on the future B+C+D count. The current block never influences its own menu. PhysicalChosen and PhysicalFocused enforce a top-level waiver when requested, including a positive residual quota and a possible single direct owner.
- PhysicalDistant, PhysicalDiscount and PhysicalFinalCap prove the one-third rate at the last boundary and the terminal average relative to a supplied table8 bound. PhysicalPrice through PhysicalTelescope prove that the label prices telescope through the actual trajectory. PhysicalLedger prices the terminal trial on the restricted seed shelves. PhysicalChannels and PhysicalContract separate the exact per-label product into the rank, marker, ordinary return and long-return terms. This yields the correct Rolling.changed transition for each realized block.
- PhysicalConserve through PhysicalUnionBound justify weighted unions while crediting each distinct archive only once. PhysicalTransfer and PhysicalComplete restore the full average before refreshing ranks and auxiliary draws. Account.complete applies to a fixed initial live set and terminal teams on stable seed shelves. It requires the initial account to be valid and a nonnegative upper for table8 at the appropriate cell. Its event includes the block cover conditions, exact initial and terminal centers and the terminal finish. PhysicalMask, PhysicalSchema and PhysicalShape remove dependence on the actual paths from the necessary row restrictions. Calendar dates outside the active interval carry no archive data.

- PhysicalProductRanks through PhysicalMergeRanks separate the rank averages at each date and eliminate the dependence of the archive set on the realized tapes. PhysicalFold through PhysicalRollup encode the resulting archive as a sequence of steps. Account.rollup pays for a union over terminal teams by one backward recursion under a single-date inequality for each initial labeling.
- PhysicalColors through PhysicalGrouped remove the labels of the successor lanes. Colors.contracted proves that the single-date inequality follows from Colors.projected, a sum over the remaining named runs, marker rows, mask, successor census and counts of labels reused for markers. The weight now uses the factorials and local fee of the rolling recurrence. Multiplicity for idle labels remains explicit.

- PhysicalChartMass and PhysicalStripMass carry the marker multiplicities and the fresh binomial factors. PhysicalLaneSum, PhysicalSupply and PhysicalRollingPrice reduce the grouped recurrence to Colors.accepts, the numerical inequalities on Rolling.Step, and the starting and terminal assumptions. PhysicalTerminalChart separates terminal factorial normalization.

### Work still required for a complete bound

1. Connect actual prior history to the ranked prefix, including tags, omitted mass and the one-use tariff for future prescribed initial markers. See [the all-load risk comparison](Uniform2754ChainRepairPhysicalRisk.md).
2. Supply the local Colors.accepts rank and menu rows and their numerical contraction. Counting the step does not verify the values evaluated at each cell.
3. Check numerical terminal, dense and large prices, the prefix coefficients and global model assumptions before replacing a receipt.

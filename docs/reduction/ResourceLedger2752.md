# Resource allocations for the 2,752-byte proof

**Scalar memory screen failed.** At 007627568d the queue lead
reported interpreter memory exceptions under `lean -M 16000`
for ScalarCellsC after 1,603 user s and ScalarCellsE after 1,402
user s. Both unsplit modules remain blocked pending measured W11
replacements. The older timing figures below retain their historical
meaning. See [the affected bundles](ScalarScreen2752.md).

[Step census](StepCensus2752.md) rows 10.7, 11.5 and 12.5 are the
three views of one allocation. Read the same suffix in all three.
Other rows check or reduce those totals and consume no second allocation.
The targets are planning choices. They do not demonstrate feasibility.

The [return tables](TradeRanks2752.md) rank alternatives by seconds and bytes per μG after milestone C.

## Accounting

The [gate plan](../Uniform2754GatePlan.md) gives 32 MiB, 1,000
entries, 8 MiB per file, 600 minutes on two CPUs and 24 GiB with
no swap. Allocate 27,852 KiB, 850 entries and 6.8 MiB per file.
Cap the sum of planned serial work at 30,600 seconds including export
and kernel replay, leaving 5,400 seconds without relying on parallel
speedup. Actual elapsed time still needs a clean verifier run. Reserve
4 GiB and assign two concurrent processes at most 10 GiB each.
The same slots are reused across all families. Adding peaks across
sequential jobs would not estimate the verifier peak. Measure the
whole process group, including mapped files, separately.

The heavy, retained, interior and late targets cover suppliers that
are absent or only partly represented in the two-root model. The
shared allocation absorbs the remaining dependency cone. One numbered
cell receives one budget even if its implementation shares a module.
Shared code has its own line. Reconcile these allocations against
the actual merged manifest before treating any margin as available.

* **accept** means the evidence covers the allocated scope within budget.
* **redo** calls for a complete comparable measurement.
* **redesign** calls for a smaller representation or cheaper check.
* **serious** flags a threat to a gate, including a measured cost at
  least twice the target or a modeled workload that could exhaust it.

## S · projected source bytes

Use ShrinkExcluded2752.py at `bramcohen/astra-w23-shrink`
`315d20a4c`, with the full ShrinkRunWidth2752 tree and the listed
excluded inputs. Keep its base `cae8a714ff` and two roots SecurityClose2752
and SecurityBands2752. In extended_projection use `315d20a4c` as RECENT
and append these redirects, using the script's u and rim prefixes.

```python
swap(rim,'OneData','OneMade')
swap(rim,'ScaleStage','ScaleBuilt')
swap(rim,'ScaleTwo','ScaleDuo')
swap(u+'ChainRadiusProofJoint','Base22','Rows22')
swap(u,'U','V','456')
swap(rim+'Reduced','Bank','Rank','0123')
swap(u+'ChainDetailed','Mean','Odds')
swap(u+'ChainDetailed','Data','Bits')
```

In the final graph traversal read all modules whose paths occur in
`git diff --name-only 9b5586cc3 6263f64d0 -- src` directly from
`bramcohen/astra-w23-product` at `6263f64d0`, in preference to any
cached row. Apply redirects to their imports too. Deduplicate by module,
check acyclicity and count the import length changes. This produces
8,695 modules, 998 redirected edges and 53,042,366 bytes. The 56 private
modules total 653,116 bytes. Even deleting every private byte leaves
18,834,818 bytes above the gate. Source bundling and the outstanding
supplier implementations are outside this model.

SHA256 of sizes.tsv is
`430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13`.
SHA256 of redirects.tsv is
`b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a`.

## C · partial queue costs

The queue report capsplit3_costs.tsv for job
`P-20261230T032701-primary-capsplit3` has 846 unique module names.
Sum seconds and maximize peak_GB, keeping the report's units.
Checking logs and compiled outputs as in WholeStatus2752 at
2598869cb gives 844 successful rows totaling 139,469 seconds.
ScalarCellsC and E failed after 1,977 and 1,429 reported seconds.
E was incorrectly flagged successful. The 651 FinalPProduct rows
total 125,184 serial seconds including both failures. At perfect
two-way parallelism even the 121,778 successful seconds would take
60,889 seconds. This work would exceed the wall limit before the
rest of the proof. The peak is 16982622208 B in ScalarCellsD.
Use the [joint verdict](GateVerdict2752.md) for corrected raw RSS
units, compatible changes and the remaining projected gaps.
The scalar split and folded checks need their own measurement.

Use the same first-match partition for S and C. Under the prefix
Uniform2752FinalPProduct, assign numbered Cell modules by load and
width. Assign StepG, Guard and GBank suffixes to the guard bundle at that pair. Include StepC for loads 7 and 8 because these combine checks.
They may also check radius and well-formedness. This is whole-module
accounting. GBankQ is shared by load. Split the remainder by Scalar,
Rank, FullLow or EBank, then residual Product. Outside this prefix,
match in order Reader or Coupled, Keygen, Verif, Image, Sign, Interior,
LateSum or WalkGuardGrid, Quiet or FinalPGuard, RimArithmetic, Chain,
Paired or Ordinary, FinalP or Columns, Transport or Outside, then
residual. The ledger groups these names under the corresponding
families. Neither file provides isolated measurements for the 44
applications of the generic aligned bounds. An absent match has
unknown cost. The two snapshots have different module sets.

## Separate workload estimates

These are planning scenarios and must not be added to S or C.

* H3 has 741,603,853 modeled emissions for 408 dates. At 19,000 to
  52,000 emissions per second one pass would take about 3.96 to
  10.84 CPU hours. The proxy rate comes from another kernel.
  The 4,000-second target needs at least 185,401 emissions per
  second even with no other costs. See HeavyResourceChecks2752 at
  `bramcohen/astra-w20-census` `1dd482577` and the front inventory
  at `3ebc95883`.
* LowBillDimensions2752 at `bramcohen/astra-w17-census` `0c7ff8993`
  counts 1,818,374 bytes for retained and source families,
  22,533,051 for interior and history, and 16,177,836 for late
  and fold. The filters include unused modules and omit dependencies.
  For the interior, 391,919,734 dense products must average at most
  6.89 microseconds each to fit 2,700 seconds before setup or replay.
  Even 10 microseconds would require 3,919 seconds. A sparse or
  shared calculation needs a measured comparison.

HeavyGateEstimate2752 and HeavyDateCosts2752.csv at
`bramcohen/astra-w20-census` `756a6b068` give the 408-date breakdown.
At 52,000 emissions per second two passes take about 28,523 seconds
for the direct count or 15,407 seconds for 400,584,212 packed emissions.
Both threaten the H3 allocation. At one KiB retained per emission the
largest shared group would require about 18.16 GiB. Bytes per emission
and measured peak remain unknown. For the heavy size estimate,
14,466,734 bytes is a filename inventory, with 14,623,406 bytes in
the proposed scenario before wiring. Neither is a closure measurement.

SignerCensusEstimates2752 at `bramcohen/w2-a5-census` `7d9904a83`
reports 15,018,450 incremental present bytes against its SecurityClose2752
graph. This projection uses different cuts from S. The isolated signer
sample contains 596 timed modules totaling 24,644.02 serial seconds and
606 RSS observations with a maximum of 7,747,715,072 bytes. Its 4,628
present modules include shared dependencies. The time comparison flags
a risk to the overall gate and cannot measure incremental signer cost.
The signer and separate file-set figures replace the corresponding
partial family views in the census. Do not add them to S or C.

The nine-load H3 alternative in HeavyNineLoads2752 at
`bramcohen/astra-w20-census` `59a32bb43` reduces 408 dates to 72
conditional on the extension argument. Two passes over about 70.14
million runs take 2,698–7,383 seconds at the same proxy rates.
The largest group at one KiB per run needs 9.14 GiB before overhead.
The shared inventory plus wiring is 1,539,521 + 27,648 = 1,567,169
bytes before new proofs. Both the 4,000 s and 10 GiB tests remain open.

For each of the 44 aligned applications, model zero separate source
bytes, process launches and standalone process memory under S.
ProductScalarStore2752 at `6263f64d0` proves tables_of_receipts_store
once for arbitrary indices, using the three projections of the same
bounds. Charge that module once in the residual bucket. Reduction
inside shared modules can still cost time and memory for individual
indices. Keep the allocations until a build measures the shared work.

The revised cuts in HeavyLoadCuts2752 at `443b9f86d` give 59,241,594
runs or 4,282,651 blocks with the same wiring estimate. The earlier estimate
uses this scenario. At the two proxy rates it gives 2,279–6,236 s
for two passes and at one KiB per run it gives a 6.86 GiB largest
group. This remains conditional on proving the extension and checking
the endpoints. For the Product sample see [Product work](ProductWork2752.md).

## Supplementary sample R

Run [ResourceSamples2752.py](scripts/ResourceSamples2752.py) with the
queue builds directory followed by SNAPSHOTS (one src folder under each nine-character prefix from GROUPS in the script, including MAIN, PRODUCT and SIGN). The report SHA256 is
`10ba0adf26583b15b61fe37f3e2a1b38dc64d218af25aa67be700642b8ec13e3`.
The script pins three jobs and each source revision. Its group numbers
are the suffixes after 10.7, 11.5 or 12.5. The filenames are disjoint
within R. They can overlap S, C, other workers' inventories and the
Heavy donor set. Do not add the samples to any parent totals.

R counts source bytes under the given prefixes. For timing and RSS
it additionally requires the queued source file to match the Git blob
by SHA256. Use the minimum single reported real time per module with
an olean and no logged error. Use maximum reported resident bytes
including failed attempts. Each fraction is covered modules divided
by candidate modules. A missing sample gives no estimate. Matching
source does not establish equal dependencies or build conditions.

The reader and signer prefixes are partial inventories. The retained
direct bucket includes Retained front infrastructure. The walk bucket
includes Source. For the interior split, use BandSieve as the first
profile proxy, the other main Interior sources as the transition
proxy, and History and Param on the separate history branch as the
remaining proxy. For late use LateDirect, ChainLateProof and LateProduct,
then the port and fold. These filename proxies can include unused
proofs. The family splits reproduce the three LowBillDimensions2752
byte totals. Keep existing S or C measurements in preference to R.

R finds 849.31 s for 11 load-6 modules outside the guard bundle.
Their maximum of 11,711,283,200 bytes exceeds the proposed per-process
target. At load 10 the StepG bundles alone take 673.19 and 660.48 s.
Even 20 of the 90 candidate physical reader files take 771.87 s,
above their 490 s allocation.

For H1 and H2 use the sweep and front estimates in HeavyGateEstimate2752
at `756a6b068` and HeavyResourceChecks2752. Use the Heavy donor bucket
jointly for H2m and H3. HeavyProjectedLoads2752 at `9f80de08f` gives
the current H3 scenario, with 891–2,438 s at 52,000–19,000 runs/s and
3.59 GiB at one KiB per run. At 4,200 runs/s it would take 11,028 s.
The earlier wiring allowance excludes new masks and proofs.

The interior memory scenario in LowBillDimensions2752 assumes 128
bytes per coefficient for the largest dense shard. For late, the
five pooled times in [LateDirectRateCache](LateDirectRateCache.md)
sum to 2,489.11 s before the opening and other work. The peak sample
and all these estimates still need confirmation on the integrated run.

The ledger now uses HeavyLeanPlan2752 at `9b010da33` for H3.
Adding 400 s per pass for setup gives 1,691–3,238 s in the two
projected scenarios, leaving 762 s in the slower one. The plan
allocates 434,176 additional bytes for 2,001,345 total across 34
modules. The 3.59 GiB payload still excludes process overhead.

ReaderPhysicalEstimate2752 at `bramcohen/astra-w19-supplier` `95cbbf0fd`
reproduces group 3.1. All 20 timed files belong to SignMenu. The
other 17 SignMenu and all 53 Reader files lack timings in this sample.
The measured subset has a 388.35 s dependency path at those durations.

### Physical reader and signer menu ownership

Worker W19 owns both parts of group 3.1 pending deduplication by
packaged path. Charge the shared allocation of 512 KiB and 490 serial
seconds once. Both parts reuse the same 10 GiB per-process limit.

| Group | Files | Bytes | Timed | Serial seconds | Peak RSS in bytes |
|---|---:|---:|---:|---:|---:|
| 3.1.1 SignMenu | 37 | 256,035 | 20 | 771.87 | 6,438,633,472 |
| 3.1.2 ReaderPhysical, ReaderOwner, ReaderMenu | 53 | 214,506 | 0 | unknown | unknown |
| Joint inventory | 90 | 470,541 | 20 | 771.87 sampled | 6,438,633,472 sampled |

The inventory leaves 53,747 bytes. The timed subset alone exceeds the
joint allocation by 281.87 s. Any signer inventory containing these
same modules must drop that overlap before combining costs. Reachability
and the remaining timings require the integrated manifest.

### Supplement to group 3.1

ReaderPhysicalTime2752 at `bramcohen/astra-w19-supplier` `c696231f7`
adds one matching SignMenuRouteKeyed and repeats 18 of the 20 R
files. The following figures replace the 20-file comparison for the
split in the census. Leave all parent samples unchanged.

| Selection | Files | Source bytes | Real seconds | CPU seconds |
|---|---:|---:|---:|---:|
| R plus RouteKeyed once | 21 | 152,900 | 804.08 | 203.78 |
| Per-file minima across both samples | 21 | 152,900 | 694.29 | 193.57 |

The first total is 771.87 + 32.21. The second takes each minimum
independently by metric and file. The two columns may select different
runs. The highest sampled resident set across the retained 21 files
is still 6,438,633,472 B. The 18 repeated files took 713.18 s and
893.91 s elapsed for 174.64 s and 171.35 s of CPU. Queue conditions
matter even with matched source.

The optimistic elapsed sum exceeds 490 s by 204.29 s before counting
the remaining 16 SignMenu files and 53 reader files. Holding the
first sample's CPU work fixed, the remaining 317,641 bytes have
286.22 CPU seconds available in a serial model with one fully used
core and no replay overhead. This requires at most 0.9011 ms/B on
average, versus 1.3328 ms/B in the sample. That is a reduction
of about 32.4 percent in CPU cost per byte for the remaining files.
This is a break-even calculation. The files differ in imports and
proof content, so it gives no measured time or RSS for the 53 reader
files. Recompute after deduplicating actual reachable modules.

## Sensitivity checks

The following estimates fill gaps in the gate rows. Each one tests
a specified workload. None measures the final submission.

* For rank bridges G1.5, interior history G5.3 and rim arithmetic
  G9.3, use a nearby H sample in the same allocation family. Multiply
  the number of R files by elapsed seconds per timed donor file.
  Carry the donor maximum RSS unchanged for a single job. The
  arithmetic is 162 × 57.11 / 3, 52 × 2244.04 / 41 and
  147 × 78.42 / 2 respectively. Donors are G1.3.4, G5.2 and G9.2.
  File count captures repeated setup. It misses differences in
  computation and file size, especially for rim arithmetic where
  S includes far more bytes. Even this model exceeds all three time
  allocations. Replay remains extra.
* In the HeavySchedule scenario below, G2 uses 1220 + 9302 + 3238
  seconds, with largest reported component 6.15 GiB. G2.2 takes
  results from both of the latter two jobs. Its incremental modeled
  computation is zero if both tables can be reused, excluding proof
  wiring. The G2.4 payload of 0.0095 GiB excludes Lean overhead.
* [AreaBlocks](AreaBlocks2752.md) §6 gives a lane peak of 8.3 GB
  and similar times for both widths. For G6.2 take 56 × 180 seconds
  before additional lanes. Treat zero savings as the observed-width
  scenario and 5040 seconds as an optimistic sensitivity only.

At the root, the window model exceeds the source cap by 18,949,680
bytes. Even perfect division of the overlapping names' serial time
between two workers exceeds ten hours by 26,838.5 seconds. This
assumes unchanged timings on those names. Two simultaneous jobs at
the C maximum would sum to about 31.63 GiB before sharing.
Scheduling, shared pages and the rest of the verifier can change
that figure. It is a stress case, with no evidence the jobs overlap.

## Integration checks

Run [GateOverlap2752.py](scripts/GateOverlap2752.py) with the S
manifest directory and C report as in [BundlePlan](BundlePlan2752.md).
This is a comparison of manifests, with no imports loaded. On the
projected roots SecurityBands2752 and SecurityClose2752 the six
local direct edges have five distinct targets. The 998 redirected
edges come from 869 callers, replacing 200 distinct old names by
191 distinct new names. Every replacement target occurs among the
listed dependencies of its caller and every replaced name is absent
from S. The 38 ChainBins names in S have empty intersection with
the 110 in C, whose times sum to 14,602 s. Thus subtracting this
sum again from the 125,677 s intersection model would undercount.
Recompute the intersection on the final graph, including new roots.

For two generated manifests compare the sorted path lists and
then the content digest at each common path. For the window model
this entails 780 source pairs, 105,008,224 bytes read across both
copies at one pass per copy. Compare
the manifest of 8,695 pre-bundle modules separately. The 850-entry
planning target allows 70 entries for directories and extras.
The window model has 56 private input modules. Changes in visibility
or scope require inspection even if the bundle order is valid.
Count all submitted entries and bytes under the official procedure
after bundling. Agreement of hashes alone is insufficient.

For numerical replacements use the pilot counts from Shrink2752
at `315d20a4c`. Cover eight direct bank producers and twenty scale
edges, the 220 width modules with 2,386 normalized theorem headers,
both initial B4 high sheets, 3,160 ledger products and 29 MiniGrid
values. The two rolling pilots add 7,599 entries. These are
different checks. Header equality and independent reconstruction
leave kernel validation open. At a failed pilot revert its entire
dependent replacement set and recompute the union of reachable
modules before pricing the replacement again.

For runtime use one digest of the submission and one fixed
toolchain for all phases. Record separate monotone timestamps for
start, end of build, end of export and end of kernel replay. Sum
consecutive differences and include any gaps in the total. Check
the declaration manifest, exit codes and final replay report.
Under the unchanged C intersection scenario the ideal build
alone exceeds 36,000 seconds, leaving no nonnegative allowance for
export or replay. For a redesigned sensitivity case take a 24,000 s
build. Export and replay then have 6,600 s combined within the
planning allocation or 12,000 s to the gate. Equal division of
the former gives 3,300 s per phase. Each extra second of source
regeneration inside the build reduces the available total by one
second at fixed other work. At 918 width evaluations, even one
additional second per evaluation would consume 918 s. These are
break-even scenarios, with no measured export or replay rate.

For each process and the enclosing verifier record peak bytes and
termination status. At 780 bundles require at least 780 module
outcomes plus export and replay. Any absent exit status, timeout,
out-of-memory event or nonzero swap usage prevents certification.
The group peak must count shared mappings once and include
descendants. With two slots at 10 GiB, at most 4 GiB remains
for all additional resident charges. For the q = 26 and 27 width
16 pilots compare each of five modules per cell to the same slot
limit. The C and E parent peaks were 15.67 and 15.63 GiB
respectively, so the required reductions to fit a slot are about
5.67 and 5.63 GiB. Both runs failed, so their figures describe
only the aborted processes. The largest C sample overall is 15.82 GiB.

[Allocation proof and reproducible check](AllocationProof2752.md) cover planning totals and shared slots. Measurements and gate decisions remain separate.

## Cost and trade register

Read each G number against the matching suffix of census rows 10.7,
11.5 and 12.5. G0 covers the whole plan. Source and time use the
shared target followed by the S or C sample where present. Only the
targets partition the allocation. C is partial, includes unsuccessful
work and excludes some suppliers. Peak shows the per-process target.
For C use peak_GB as a rounded label and the raw byte logs for arithmetic.
Supplementary R estimates are in the individual gate rows. A target
alone gives no observation. @ followed by a number refers to a census
step. Each referenced cap applies once to the entire bill. A dash
means no independent charge or no recorded candidate. See
[the census](StepCensus2752.md#cost-and-trade-columns) for conventions.

For the low bill, [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
requires F + J + L ≤ 4711.5, with retained limit F + 0.123.
Keeping the proposed joint bound J = 2135.5 at F = 1136 and L = 1144
would leave 296 μG inside this balance. This conditional difference
assumes direct use of the balance theorem, before weakening J to
2530580843 / 2^20. Charge it once across these three lines. It is
neither an established saving nor an increment to the global security
budget. In particular the 10375 low cap already includes these costs.

The D8 to D16 candidate comes from [AreaBlocks](AreaBlocks2752.md)
§§2 and 6. Its price difference is 36.4 − 9.25 = 27.15 μG on the
incomplete line. Use 56 lanes at 180 seconds each for D8.
The regular D16 row ratio is 17536/29056 by [AreaMix](AreaMix2752.md).
At constant time per row this saves 3996.47 CPU seconds rounded down
with no source credit because the lane count
is unchanged. The same note also reports similar lane times at both
widths, so a zero saving is possible. Measure both widths on the same
lanes before ranking. No margin is committed. The zero-cost ideas
are separate from ratios with positive denominators. The window
estimate uses the difference 53,042,366 − 52,504,112 from
[BundlePlan](BundlePlan2752.md), before packaging extras.

| Group | Family | μG | source B | check s | peak GiB | trade |
|---|---|---|---:|---:|---:|---|
| G0 | Allocation | — | 28520448 · S 53042366 | 30600 · C 142875 | 10 target | spend · 0 μG / ? s / −538254 B · window bundling |
| G1 | FinalPProduct | — | 7340032 · S 13809798 | 6500 · C 125184 | 10 target | — |
| G1.1 | Product cells excluding guard bundles | — | 3932160 · S 8321647 | 4000 · C 89206 | 10 target | spend · 0 μG · pack comparisons, savings ? |
| G1.1.1 | Load 6 width 16 · 1.6.2.1 | — | 98304 · S 386581 | 100 | 10 target | — |
| G1.1.2 | Load 7 width 16 · 1.6.2.2 | — | 98304 · S 74108 | 100 · C 516 | 10 target | — |
| G1.1.3 | Load 8 width 16 · 1.6.2.3 | — | 98304 · S 97123 | 100 · C 724 | 10 target | — |
| G1.1.4 | Load 9 width 16 · 1.6.2.4 | — | 98304 · S 160455 | 100 · C 2019 | 10 target | — |
| G1.1.5 | Load 10 width 16 · 1.6.2.5 | — | 98304 · S 165986 | 100 · C 50 | 10 target | — |
| G1.1.6 | Load 11 width 16 · 1.6.2.6 | — | 98304 · S 182159 | 100 · C 2047 | 10 target | — |
| G1.1.7 | Load 12 width 16 · 1.6.2.7 | — | 98304 · S 186959 | 100 · C 2441 | 10 target | — |
| G1.1.8 | Load 13 width 16 · 1.6.2.8 | — | 98304 · S 192216 | 100 · C 2364 | 10 target | — |
| G1.1.9 | Load 14 width 16 · 1.6.2.9 | — | 98304 · S 196723 | 100 · C 2190 | 10 target | — |
| G1.1.10 | Load 15 width 16 · 1.6.2.10 | — | 98304 · S 201020 | 100 · C 2028 | 10 target | — |
| G1.1.11 | Load 16 width 16 · 1.6.2.11 | — | 98304 · S 205492 | 100 · C 2113 | 10 target | — |
| G1.1.12 | Load 17 width 16 · 1.6.2.12 | — | 98304 · S 209871 | 100 · C 1931 | 10 target | — |
| G1.1.13 | Load 18 width 16 · 1.6.2.13 | — | 98304 · S 214104 | 100 · C 2008 | 10 target | — |
| G1.1.14 | Load 19 width 16 · 1.6.2.14 | — | 98304 · S 218223 | 100 · C 2214 | 10 target | — |
| G1.1.15 | Load 20 width 16 · 1.6.2.15 | — | 98304 · S 221533 | 100 · C 2406 | 10 target | — |
| G1.1.16 | Load 21 width 16 · 1.6.2.16 | — | 98304 · S 225603 | 100 · C 2627 | 10 target | — |
| G1.1.17 | Load 22 width 16 · 1.6.2.17 | — | 98304 · S 229147 | 100 · C 2861 | 10 target | — |
| G1.1.18 | Load 23 width 16 · 1.6.2.18 | — | 98304 · S 232612 | 100 · C 3025 | 10 target | — |
| G1.1.19 | Load 24 width 16 · 1.6.2.19 | — | 98304 · S 235292 | 100 · C 3748 | 10 target | — |
| G1.1.20 | Load 25 width 16 · 1.6.2.20 | — | 98304 · S 237614 | 100 · C 2649 | 10 target | — |
| G1.1.21 | Load 26 width 16 · 1.6.2.21 | — | 98304 · S 240897 | 100 · C 2665 | 10 target | — |
| G1.1.22 | Load 27 width 16 · 1.6.2.22 | — | 98304 · S 243696 | 100 · C 2860 | 10 target | — |
| G1.1.23 | Load 9 width 32 · 1.6.2.23 | — | 98304 · S 160575 | 100 · C 2102 | 10 target | — |
| G1.1.24 | Load 10 width 32 · 1.6.2.24 | — | 98304 · S 166126 | 100 · C 53 | 10 target | — |
| G1.1.25 | Load 11 width 32 · 1.6.2.25 | — | 98304 · S 182350 | 100 · C 2066 | 10 target | — |
| G1.1.26 | Load 12 width 32 · 1.6.2.26 | — | 98304 · S 187213 | 100 · C 2460 | 10 target | — |
| G1.1.27 | Load 13 width 32 · 1.6.2.27 | — | 98304 · S 192468 | 100 · C 2346 | 10 target | — |
| G1.1.28 | Load 14 width 32 · 1.6.2.28 | — | 98304 · S 197026 | 100 · C 2054 | 10 target | — |
| G1.1.29 | Load 15 width 32 · 1.6.2.29 | — | 98304 · S 201310 | 100 · C 2109 | 10 target | — |
| G1.1.30 | Load 16 width 32 · 1.6.2.30 | — | 98304 · S 205863 | 100 · C 2140 | 10 target | — |
| G1.1.31 | Load 17 width 32 · 1.6.2.31 | — | 98304 · S 210266 | 100 · C 2003 | 10 target | — |
| G1.1.32 | Load 18 width 32 · 1.6.2.32 | — | 98304 · S 214548 | 100 · C 2091 | 10 target | — |
| G1.1.33 | Load 19 width 32 · 1.6.2.33 | — | 98304 · S 218701 | 100 · C 2275 | 10 target | — |
| G1.1.34 | Load 20 width 32 · 1.6.2.34 | — | 98304 · S 222025 | 100 · C 2667 | 10 target | — |
| G1.1.35 | Load 21 width 32 · 1.6.2.35 | — | 98304 · S 226157 | 100 · C 2467 | 10 target | — |
| G1.1.36 | Load 22 width 32 · 1.6.2.36 | — | 98304 · S 229751 | 100 · C 3156 | 10 target | — |
| G1.1.37 | Load 23 width 32 · 1.6.2.37 | — | 98304 · S 233193 | 100 · C 2789 | 10 target | — |
| G1.1.38 | Load 24 width 32 · 1.6.2.38 | — | 98304 · S 235928 | 100 · C 5760 | 10 target | — |
| G1.1.39 | Load 25 width 32 · 1.6.2.39 | — | 98304 · S 238872 | 100 · C 2511 | 10 target | — |
| G1.1.40 | Load 26 width 32 · 1.6.2.40 | — | 98304 · S 241861 | 100 · C 2671 | 10 target | — |
| G1.2 | Cell guard bundles | — | 327680 · S 1305599 | 400 · C 22036 | 10 target | — |
| G1.2.1 | Load 6 width 16 · 1.6.2.1 guard | — | 8192 · S 11815 | 10 | 10 target | — |
| G1.2.2 | Load 7 width 16 · 1.6.2.2 guard | — | 8192 · S 30198 | 10 · C 421 | 10 target | — |
| G1.2.3 | Load 8 width 16 · 1.6.2.3 guard | — | 8192 · S 41584 | 10 · C 602 | 10 target | — |
| G1.2.4 | Load 9 width 16 · 1.6.2.4 guard | — | 8192 · S 32941 | 10 · C 630 | 10 target | — |
| G1.2.5 | Load 10 width 16 · 1.6.2.5 guard | — | 8192 · S 33032 | 10 | 10 target | — |
| G1.2.6 | Load 11 width 16 · 1.6.2.6 guard | — | 8192 · S 33032 | 10 · C 627 | 10 target | — |
| G1.2.7 | Load 12 width 16 · 1.6.2.7 guard | — | 8192 · S 33032 | 10 · C 698 | 10 target | — |
| G1.2.8 | Load 13 width 16 · 1.6.2.8 guard | — | 8192 · S 33032 | 10 · C 567 | 10 target | — |
| G1.2.9 | Load 14 width 16 · 1.6.2.9 guard | — | 8192 · S 33032 | 10 · C 550 | 10 target | — |
| G1.2.10 | Load 15 width 16 · 1.6.2.10 guard | — | 8192 · S 33032 | 10 · C 556 | 10 target | — |
| G1.2.11 | Load 16 width 16 · 1.6.2.11 guard | — | 8192 · S 33032 | 10 · C 545 | 10 target | — |
| G1.2.12 | Load 17 width 16 · 1.6.2.12 guard | — | 8192 · S 33032 | 10 · C 537 | 10 target | — |
| G1.2.13 | Load 18 width 16 · 1.6.2.13 guard | — | 8192 · S 33032 | 10 · C 549 | 10 target | — |
| G1.2.14 | Load 19 width 16 · 1.6.2.14 guard | — | 8192 · S 33032 | 10 · C 579 | 10 target | — |
| G1.2.15 | Load 20 width 16 · 1.6.2.15 guard | — | 8192 · S 33032 | 10 · C 632 | 10 target | — |
| G1.2.16 | Load 21 width 16 · 1.6.2.16 guard | — | 8192 · S 33032 | 10 · C 719 | 10 target | — |
| G1.2.17 | Load 22 width 16 · 1.6.2.17 guard | — | 8192 · S 33032 | 10 · C 676 | 10 target | — |
| G1.2.18 | Load 23 width 16 · 1.6.2.18 guard | — | 8192 · S 33032 | 10 · C 709 | 10 target | — |
| G1.2.19 | Load 24 width 16 · 1.6.2.19 guard | — | 8192 · S 33032 | 10 · C 587 | 10 target | — |
| G1.2.20 | Load 25 width 16 · 1.6.2.20 guard | — | 8192 · S 33032 | 10 · C 569 | 10 target | — |
| G1.2.21 | Load 26 width 16 · 1.6.2.21 guard | — | 8192 · S 33032 | 10 · C 549 | 10 target | — |
| G1.2.22 | Load 27 width 16 · 1.6.2.22 guard | — | 8192 · S 33032 | 10 · C 637 | 10 target | — |
| G1.2.23 | Load 9 width 32 · 1.6.2.23 guard | — | 8192 · S 32941 | 10 · C 632 | 10 target | — |
| G1.2.24 | Load 10 width 32 · 1.6.2.24 guard | — | 8192 · S 33032 | 10 | 10 target | — |
| G1.2.25 | Load 11 width 32 · 1.6.2.25 guard | — | 8192 · S 33032 | 10 · C 612 | 10 target | — |
| G1.2.26 | Load 12 width 32 · 1.6.2.26 guard | — | 8192 · S 33032 | 10 · C 644 | 10 target | — |
| G1.2.27 | Load 13 width 32 · 1.6.2.27 guard | — | 8192 · S 33032 | 10 · C 554 | 10 target | — |
| G1.2.28 | Load 14 width 32 · 1.6.2.28 guard | — | 8192 · S 33032 | 10 · C 559 | 10 target | — |
| G1.2.29 | Load 15 width 32 · 1.6.2.29 guard | — | 8192 · S 33032 | 10 · C 550 | 10 target | — |
| G1.2.30 | Load 16 width 32 · 1.6.2.30 guard | — | 8192 · S 33032 | 10 · C 503 | 10 target | — |
| G1.2.31 | Load 17 width 32 · 1.6.2.31 guard | — | 8192 · S 33032 | 10 · C 491 | 10 target | — |
| G1.2.32 | Load 18 width 32 · 1.6.2.32 guard | — | 8192 · S 33032 | 10 · C 548 | 10 target | — |
| G1.2.33 | Load 19 width 32 · 1.6.2.33 guard | — | 8192 · S 33032 | 10 · C 565 | 10 target | — |
| G1.2.34 | Load 20 width 32 · 1.6.2.34 guard | — | 8192 · S 33032 | 10 · C 518 | 10 target | — |
| G1.2.35 | Load 21 width 32 · 1.6.2.35 guard | — | 8192 · S 33032 | 10 · C 721 | 10 target | — |
| G1.2.36 | Load 22 width 32 · 1.6.2.36 guard | — | 8192 · S 33032 | 10 · C 689 | 10 target | — |
| G1.2.37 | Load 23 width 32 · 1.6.2.37 guard | — | 8192 · S 33032 | 10 · C 725 | 10 target | — |
| G1.2.38 | Load 24 width 32 · 1.6.2.38 guard | — | 8192 · S 33032 | 10 · C 600 | 10 target | — |
| G1.2.39 | Load 25 width 32 · 1.6.2.39 guard | — | 8192 · S 33032 | 10 · C 628 | 10 target | — |
| G1.2.40 | Load 26 width 32 · 1.6.2.40 guard | — | 8192 · S 33032 | 10 · C 558 | 10 target | — |
| G1.3 | Shared GBankQ banks | — | 258048 · S 225915 | 420 · C 2786 | 10 target | — |
| G1.3.1 | Shared bank for load 7 | — | 12288 · S 10685 | 20 · C 146 | 10 target | — |
| G1.3.2 | Shared bank for load 8 | — | 12288 · S 10685 | 20 · C 123 | 10 target | — |
| G1.3.3 | Shared bank for load 9 | — | 12288 · S 10685 | 20 · C 159 | 10 target | — |
| G1.3.4 | Shared bank for load 10 | — | 12288 · S 10770 | 20 | 10 target | — |
| G1.3.5 | Shared bank for load 11 | — | 12288 · S 10770 | 20 · C 108 | 10 target | — |
| G1.3.6 | Shared bank for load 12 | — | 12288 · S 10770 | 20 · C 119 | 10 target | — |
| G1.3.7 | Shared bank for load 13 | — | 12288 · S 10770 | 20 · C 117 | 10 target | — |
| G1.3.8 | Shared bank for load 14 | — | 12288 · S 10770 | 20 · C 123 | 10 target | — |
| G1.3.9 | Shared bank for load 15 | — | 12288 · S 10770 | 20 · C 158 | 10 target | — |
| G1.3.10 | Shared bank for load 16 | — | 12288 · S 10770 | 20 · C 168 | 10 target | — |
| G1.3.11 | Shared bank for load 17 | — | 12288 · S 10770 | 20 · C 111 | 10 target | — |
| G1.3.12 | Shared bank for load 18 | — | 12288 · S 10770 | 20 · C 139 | 10 target | — |
| G1.3.13 | Shared bank for load 19 | — | 12288 · S 10770 | 20 · C 161 | 10 target | — |
| G1.3.14 | Shared bank for load 20 | — | 12288 · S 10770 | 20 · C 164 | 10 target | — |
| G1.3.15 | Shared bank for load 21 | — | 12288 · S 10770 | 20 · C 189 | 10 target | — |
| G1.3.16 | Shared bank for load 22 | — | 12288 · S 10770 | 20 · C 117 | 10 target | — |
| G1.3.17 | Shared bank for load 23 | — | 12288 · S 10770 | 20 · C 160 | 10 target | — |
| G1.3.18 | Shared bank for load 24 | — | 12288 · S 10770 | 20 · C 125 | 10 target | — |
| G1.3.19 | Shared bank for load 25 | — | 12288 · S 10770 | 20 · C 88 | 10 target | — |
| G1.3.20 | Shared bank for load 26 | — | 12288 · S 10770 | 20 · C 161 | 10 target | — |
| G1.3.21 | Shared bank for load 27 | — | 12288 · S 10770 | 20 · C 150 | 10 target | — |
| G1.4 | Scalar checks | — | 262144 · S 85428 | 400 · C 8344 | 10 target | spend · 0 μG · fold scalar checks, savings ? |
| G1.5 | Rank certificates and bridges | — | 655360 · S 897187 | 320 · model 3083.94 s | 10 target · model 6.411 GiB | — |
| G1.6 | FullLow and EBank | — | 1433600 · S 1845398 | 620 · C 2719 | 10 target | — |
| G1.7 | Dispatch and shared Product lemmas | — | 471040 · S 1128624 | 340 · C 93 | 10 target | — |
| G2 | Heavy bills | @1.3 | 4718592 | 6900 · model 13760 s partial | 10 target · model 6.15 GiB component | — |
| G2.1 | H3 | @1.3 | 2662400 | 4000 | 10 target | — |
| G2.2 | H2m | @1.3 | 786432 | 1100 · model shared 9302 + 3238 s | 10 target · model shared 6.15 GiB | — |
| G2.3 | H2 | @1.3 | 655360 | 1000 | 10 target | — |
| G2.4 | H1 | @1.3 | 614400 | 800 · model 1220 s | 10 target · model 0.0095 GiB payload | — |
| G3 | Reader and comparisons | — | 2621440 · S 24973 | 2400 · C 672 | 10 target | — |
| G3.1 | Physical cache and menu | — | 524288 | 490 | 10 target | — |
| G3.2 | Measure and lookup | — | 524288 | 460 | 10 target | — |
| G3.3 | Nonce and release | — | 524288 | 490 | 10 target | — |
| G3.4 | Payment and ring read | — | 524288 | 490 | 10 target | — |
| G3.5 | Grid, comparisons and assembly | — | 524288 · S 24973 | 470 · C 672 | 10 target | — |
| G4 | Retained bill | @6.1 | 1048576 | 1400 | 10 target | — |
| G4.1 | Direct cases | @6.1 | 262144 | 300 | 10 target | — |
| G4.2 | Walk cases | @6.1 | 786432 | 1100 | 10 target | — |
| G5 | Interior bill | @6.2 | 2097152 · S 283189 | 2700 | 10 target | — |
| G5.1 | First profiles | @6.2 | 786432 | 900 | 10 target | — |
| G5.2 | Ordinary transitions | @6.2 | 786432 | 1200 | 10 target | — |
| G5.3 | History, tags and readout | @6.2 | 524288 · S 283189 | 600 · model 2846.10 s | 10 target · model 8.930 GiB | — |
| G6 | Late bill | @6.3 | 1572864 | 2100 | 10 target | — |
| G6.1 | Direct | @6.3 | 524288 | 600 | 10 target | — |
| G6.2 | Incomplete | @6.3 | 786432 | 1200 · model 10080 s | 10 target · model 8.3 GB lane | spend · +27.15 μG / −3996.47 s / 0 B · D8→16 regular rows, 56 lanes |
| G6.3 | WalkGuardGrid and totals | @6.3 | 262144 | 300 | 10 target | — |
| G7 | Signer | — | 2097152 · S 465981 | 1400 | 10 target | — |
| G7.1 | A5 and lower builders | — | 917504 | 600 | 10 target | — |
| G7.2 | Cap and owner walk | — | 786432 | 500 | 10 target | — |
| G7.3 | Issue wire and signer closure | — | 393216 · S 465981 | 300 | 10 target | — |
| G8 | Image, keygen and verifier | — | 1048576 · S 1622357 | 900 | 10 target | — |
| G8.1 | Image and switch | — | 393216 · S 403877 | 300 | 10 target | — |
| G8.2 | Keygen | — | 262144 · S 144213 | 200 | 10 target | — |
| G8.3 | Verifier | — | 393216 · S 1074267 | 400 | 10 target | — |
| G9 | Shared infrastructure and final assembly | — | 5976064 · S 36836068 | 6300 · C 17019 | 10 target | — |
| G9.1 | Aligned cell applications | — | 90112 | 88 | 10 target | — |
| G9.1.1 | Aligned load 1, width 16 · 1.6.6.1 | — | 2048 | 2 | 10 target | — |
| G9.1.2 | Aligned load 2, width 16 · 1.6.6.2 | — | 2048 | 2 | 10 target | — |
| G9.1.3 | Aligned load 3, width 16 · 1.6.6.3 | — | 2048 | 2 | 10 target | — |
| G9.1.4 | Aligned load 4, width 16 · 1.6.6.4 | — | 2048 | 2 | 10 target | — |
| G9.1.5 | Aligned load 5, width 16 · 1.6.6.5 | — | 2048 | 2 | 10 target | — |
| G9.1.6 | Aligned load 28, width 16 · 1.6.6.6 | — | 2048 | 2 | 10 target | — |
| G9.1.7 | Aligned load 1, width 32 · 1.6.6.7 | — | 2048 | 2 | 10 target | — |
| G9.1.8 | Aligned load 2, width 32 · 1.6.6.8 | — | 2048 | 2 | 10 target | — |
| G9.1.9 | Aligned load 3, width 32 · 1.6.6.9 | — | 2048 | 2 | 10 target | — |
| G9.1.10 | Aligned load 4, width 32 · 1.6.6.10 | — | 2048 | 2 | 10 target | — |
| G9.1.11 | Aligned load 5, width 32 · 1.6.6.11 | — | 2048 | 2 | 10 target | — |
| G9.1.12 | Aligned load 6, width 32 · 1.6.6.12 | — | 2048 | 2 | 10 target | — |
| G9.1.13 | Aligned load 7, width 32 · 1.6.6.13 | — | 2048 | 2 | 10 target | — |
| G9.1.14 | Aligned load 8, width 32 · 1.6.6.14 | — | 2048 | 2 | 10 target | — |
| G9.1.15 | Aligned load 27, width 32 · 1.6.6.15 | — | 2048 | 2 | 10 target | — |
| G9.1.16 | Aligned load 28, width 32 · 1.6.6.16 | — | 2048 | 2 | 10 target | — |
| G9.1.17 | Aligned load 1, width 64 · 1.6.6.17 | — | 2048 | 2 | 10 target | — |
| G9.1.18 | Aligned load 2, width 64 · 1.6.6.18 | — | 2048 | 2 | 10 target | — |
| G9.1.19 | Aligned load 3, width 64 · 1.6.6.19 | — | 2048 | 2 | 10 target | — |
| G9.1.20 | Aligned load 4, width 64 · 1.6.6.20 | — | 2048 | 2 | 10 target | — |
| G9.1.21 | Aligned load 5, width 64 · 1.6.6.21 | — | 2048 | 2 | 10 target | — |
| G9.1.22 | Aligned load 6, width 64 · 1.6.6.22 | — | 2048 | 2 | 10 target | — |
| G9.1.23 | Aligned load 7, width 64 · 1.6.6.23 | — | 2048 | 2 | 10 target | — |
| G9.1.24 | Aligned load 8, width 64 · 1.6.6.24 | — | 2048 | 2 | 10 target | — |
| G9.1.25 | Aligned load 9, width 64 · 1.6.6.25 | — | 2048 | 2 | 10 target | — |
| G9.1.26 | Aligned load 10, width 64 · 1.6.6.26 | — | 2048 | 2 | 10 target | — |
| G9.1.27 | Aligned load 11, width 64 · 1.6.6.27 | — | 2048 | 2 | 10 target | — |
| G9.1.28 | Aligned load 12, width 64 · 1.6.6.28 | — | 2048 | 2 | 10 target | — |
| G9.1.29 | Aligned load 13, width 64 · 1.6.6.29 | — | 2048 | 2 | 10 target | — |
| G9.1.30 | Aligned load 14, width 64 · 1.6.6.30 | — | 2048 | 2 | 10 target | — |
| G9.1.31 | Aligned load 15, width 64 · 1.6.6.31 | — | 2048 | 2 | 10 target | — |
| G9.1.32 | Aligned load 16, width 64 · 1.6.6.32 | — | 2048 | 2 | 10 target | — |
| G9.1.33 | Aligned load 17, width 64 · 1.6.6.33 | — | 2048 | 2 | 10 target | — |
| G9.1.34 | Aligned load 18, width 64 · 1.6.6.34 | — | 2048 | 2 | 10 target | — |
| G9.1.35 | Aligned load 19, width 64 · 1.6.6.35 | — | 2048 | 2 | 10 target | — |
| G9.1.36 | Aligned load 20, width 64 · 1.6.6.36 | — | 2048 | 2 | 10 target | — |
| G9.1.37 | Aligned load 21, width 64 · 1.6.6.37 | — | 2048 | 2 | 10 target | — |
| G9.1.38 | Aligned load 22, width 64 · 1.6.6.38 | — | 2048 | 2 | 10 target | — |
| G9.1.39 | Aligned load 23, width 64 · 1.6.6.39 | — | 2048 | 2 | 10 target | — |
| G9.1.40 | Aligned load 24, width 64 · 1.6.6.40 | — | 2048 | 2 | 10 target | — |
| G9.1.41 | Aligned load 25, width 64 · 1.6.6.41 | — | 2048 | 2 | 10 target | — |
| G9.1.42 | Aligned load 26, width 64 · 1.6.6.42 | — | 2048 | 2 | 10 target | — |
| G9.1.43 | Aligned load 27, width 64 · 1.6.6.43 | — | 2048 | 2 | 10 target | — |
| G9.1.44 | Aligned load 28, width 64 · 1.6.6.44 | — | 2048 | 2 | 10 target | — |
| G9.2 | Quiet and guard infrastructure | — | 458752 · S 471373 | 600 | 10 target | — |
| G9.3 | Rim arithmetic | — | 1048576 · S 7494016 | 1250 · model 5763.87 s | 10 target · model 7.076 GiB | — |
| G9.4 | Chain outside Product | — | 786432 · S 3067407 | 900 · C 16311 | 10 target | — |
| G9.5 | Paired and ordinary | — | 786432 · S 3934162 | 900 | 10 target | — |
| G9.6 | Other FinalP and columns | — | 524288 · S 969669 | 500 · C 375 | 10 target | — |
| G9.7 | Transport and outside | — | 655360 · S 2451802 | 750 · C 43 | 10 target | — |
| G9.8 | Shared dependencies and remaining roots | — | 1626112 · S 18447639 | 1312 · C 290 | 10 target | — |

### Supplier scenarios

Rows 3 and 6 give alternative designs for the Heavy and low bills.
These replace the corresponding family estimates in their own
scenarios. Adding them to G2 or G4–G6 would double count costs.

* HeavySchedule2752 in `bramcohen/astra-w20-census` at `a1e4b58db`
  prices a change to the 408-cell supplier and assembly together.
  Its statement concerns only the summed endpoint. Add security
  charges 3.1 through 3.5 once. The front and middle share F at 3.2,
  and the middle and final share D at 3.4. The partial time uses two
  passes at 19,000/s. The 3.4 trade compares two fallbacks only if
  nine leaves do not fit. It saves nothing over the nine-leaf plan.
* LowBillTrades2752 in `bramcohen/astra-w17-census` at `23ed56d2e`
  uses a dense baseline. The large time delta in 6.1.3 cannot be
  taken again after an alternative reduction of that loop. Positive
  source deltas consume space. The internal caps exclude the fixed
  0.123 correction and share the conditional balance above.

| Step | Scope | μG | source B | check s | peak GiB | trade |
|---|---|---|---:|---:|---:|---|
| 2 | Compose the physical reader under the Mixed, Across, eligibleCut, beforeOwner and first-transfer premises, with external payment and installation inputs | 0 | 470541 | 2975.53 | 10 | — |
| 2.4.3 | Construct a synchronized owner induction with two answer functions | 0 | @2 | @2 | @2 | spend · +0 μG / −66 s / −24000 B · reuse traversal with two tip rules |
| 3 | Close hH1 by LargePort.heavy_of_retained with 10^6 × largeBill coreHeavy ≤ 71358/100 | 711.717263898 | 14928558 | 13760 | ? | — |
| 3.1 | sweepRetained for 78 live rows q ≥ 46 including sweepCharge | 5.039516449 | 273951 | 1220 | 0.0095 | — |
| 3.1.3 | Compute the eight disjoint exit brackets at fixed endpoint prices | @3.1 | @3.1 | @3.1 | @3.1 | spend · +0.048457 μG / −703 s / +4096 B · 287 sweep brackets, alternatives in HeavyTrades ↔ buy · −49772 ticks / +309 s / 0 B · refine 287 to 435 |
| 3.1.3.1 | Partition adjusted exits by 1,2,3,5,8,13,20,29 with block-zero width-16 adjustment two (direct computation) | @3.1 | @3.1 | @3.1 | @3.1 | buy · −270817 ticks / +17 s / +1024 B · B4eight on 624, interpreter shared |
| 3.2 | firstRetained for 51 live rows q < 46 summing j < 26 with spillS | 372.402800560 | 12653262 | 9302 | 6.15 | — |
| 3.2.3.1 | Supply Tables.front for every endpoint and supported flag at j < 36 | @3.2 | @3.2 | @3.2 | @3.2 | spend · +0.000003 μG / −1170 s / −268230 B · merge (13,33] in both rows, omit rates 50/52/53 |
| 3.2.3.2 | Supply Tables.middle on the same domain for every j < s < 36 | @3.2 | @3.2 | @3.2 | @3.2 | spend · +0 μG / −0 s / −713310 B · donor dictionary by date |
| 3.2.3.2.5 | Check the eleven SelCheck polynomial tables at their exact coverages | @3.2 | @3.2 | @3.2 | @3.2 | spend · +0 μG / −0 s / −2024184 B · selection term dictionary |
| 3.2.4 | Pass from firstOriginal to firstPrice by saving 1518252 ticks in the split cell | @3.2 | @3.2 | @3.2 | @3.2 | spend · +1.476013 μG / −60 s / −0 B · drop split including middle, compare to tight split ↔ buy · −1547711 ticks / +60 s / 0 B · tight split from unsplit |
| 3.3 | middleRetained via FirstSource.middle on j ∈ [26,36) for 51 live rows without spill | 8.856187821 | @3.4 | ? | ? | — |
| 3.4 | finalDate via RouteDigits.final_of_paired for 408 unrestricted date cells | 225.802865029 | 2001345 | 3238 | 3.59 | spend · +0 μG / −62 s / −1024 B · 2 GiB fallback vs aligned fours |
| 3.4.4 | Supply checks with one common cut per row for all eight pairedTicks caps | @3.4 | @3.4 | @3.4 | @3.4 | spend · +0.708087 μG / −48 s / −0 B · raise four projected cuts by two |
| 3.5 | Assemble the four estimates with heavy_of_retained | 99.615894040 | ? | ? | ? | — |
| 4 | Realize the source law, common exterior, free completions, live fees and physical lookup on one installed population | 0 | 502048 | 4595.54 | 10 | spend · 0 μG / −429.80 s / −80722 B · common AtPair receipt |
| 5 | Instantiate the nonce, service and verifier inputs of installedPath2752_place_pop for the switched programs | 0 | 791701 | 7108.21 | 10 | — |
| 5.10.2.3 | Compare 215 files totaling 791701 bytes to 512 KiB with conditional direct rows and shared setup savings | 0 | @5 | @5 | @5 | spend · +0 μG / −319.49 s / −81671 B · direct rows and shared setup |
| 6 | Supply all three prices to the implication at 6.4 | 10375 | 40529261 | 75687 | 7.2 | — |
| 6.1 | Supply both numerator families to retain_of_numerators for ∑ retainedAt ≤ 1136.123 | 1136 | 1818374 | 65767 | 7 | buy · −4.579066021 μG / +2 s / +4096 B · retain sum before weakening |
| 6.1.2 | DirectNumerators for t=q−1 from final_sound.1 and 6.1.4 | 1016.573717 | @6.1 | 1314 | @6.1 | spend · +0.028091 μG / −168.117936 s / +20000 B · open ranks from six entrants |
| 6.1.3 | WalkNumerators for t=q−1 from final_sound.2 and 6.1.4 | 113.464697411 | 523775 | 64453 | 7 | spend · +0.866222806 μG / −63243.93168 s / +95000 B · broad rank envelope and one late entrant |
| 6.1.3.1 | walk_checked converts WalkChecks to FixedUnit.total ≤ firstLimit | @6.1.3 | @6.1 | @6.1.3 | @6.1 | REJECTED · WalkCombinedAge 21301 s loops vs 1100 s, no savings credited |
| 6.1.3.2 | All active finalWidths conjuncts by load and width | @6.1.3 | 523775 | 64453 | 7 | spend · +0.057900567 μG / −443.34255 s / +25000 B · terminal panel pooling at seven |
| 6.2 | joint gives 2^20·totalCost exactRows ≤ 2530580843 via ticketJoint at 4271/2 | 2135.5 | 22533051 | 3920 | 7.2 | spend · +47 μG / −42.53485 s / −15000 B · strict binary profile |
| 6.2.3 | price gives 257·exactSum f ≤ 572283269120 | @6.2 | @6.2 | @6.2 | @6.2 | spend · +0.961780548095703125 μG / −13.33428 s / +4096 B · 27 removals |
| 6.2.3.1 | Sum cs75 to 2220768243 and multiply by 257 to check the budget | @6.2 | @6.2 | @6.2 | @6.2 | buy · −6285115 ticks / +2 s / +4096 B · strict pair ceilings |
| 6.2.3.2 | Bound W·pairY / ((16·2^k)^q·2^200) by cs75 over 75 pairs | 2117.889636039734 | @6.2 | @6.2 | @6.2 | spend · +0 μG / −13.65260 s / +0 B · drop splits instead of binary profile |
| 6.3 | late via Uniform2752LatePort.lateSum2752 gives lateSum ≤ 1144 | 1144 | 16177836 | 6000 | 6 | — |
| 6.3.1.1 | lateDirect2752 uses Six.weighted to give pooled direct ≤ 723609753 | 690.0880365371704 | @6.3 | @6.3 | @6.3 | spend · +0 μG / +12.96620 s / −808473 B · lossless exponent predictor on shared banks |
| 6.3.1.1.2 | LateDirectChecked.verified via from_loads bounds acrossDates by directFee for q≥7 | 674.5101623535156 | @6.3 | @6.3 | @6.3 | spend · +0 μG / +0 s / −162088 B · nine stored mantissa bits after prediction |
| 7 | Assemble the reader and companion certificate from the installed signer fields | — | @G7 | @G7 | @G7 | — |
| 7.1.1.2 | Compute the selected signing image from SignLogImage2752 and SignLogCode2752 | — | @G7.3 | @G7.3 | @G7.3 | spend · 0 μG / −0 s / −37041 B · share identical signer code blocks after zero trimming, medium risk bf403d3e7 |
| 7.5.7 | Derive internal frame residue from both row bounds for the S11 owner supplier | — | @G7.1 | @G7.1 | @G7.1 | spend · 0 μG / −0 s / +48 B · internal header and both applications 622738b4a |
| 7.5.8 | Recover ordered HT3 builder queries for the retained startup prefix | — | @G7.1 | @G7.1 | @G7.1 | spend · 0 μG / −0 s / +971 B · attempted memory repair after interpreter failure bbbcaa9d3 |
| 7.5.9 | Initialize the zero range using the signing submission input | — | @G7.1 | @G7.1 | @G7.1 | spend · 0 μG / −0 s / +5 B · boot range and address rewrites 93f4e903d |
| 7.5.10 | Carry owner menu parameters across installation before specializing to the decoded state | — | @G7.1 | @G7.1 | @G7.1 | spend · 0 μG / −0 s / +758 B · proposed owner installation memory repair 66c62ad3f |
| 7.6.1 | Supply boot by physicalBootGoal from bootOfBatch | — | @G7.3 | @G7.3 | @G7.3 | spend · 0 μG / −0 s / −27879 B · project weaker HT3 walk proofs from event witnesses, high risk 27433c21f |
| 7.6.4 | exec_floor adds the startup and scan lower bounds | — | @G7.3 | @G7.3 | @G7.3 | spend · 0 μG / −0 s / −20414 B · extract CallTrace.of_run once with 1.4, medium risk f0f84c77e |
| 7.8.5.5 | Bound the actual fresh charge by the HT2 account using all four conditional laws | — | @G7.2 | @G7.2 | @G7.2 | spend · 0 μG / −39 s / −2144396 B · exact row runs and endpoint checks, scenario at 3e8401093 |
| 7.8.5.5.12.11 | Carry the target agreement through productOfReturns | — | @G7.2 | @G7.2 | @G7.2 | spend · 0 μG / −0 s / −712697 B · split lower leaf comparisons from old join in signer overlay, medium risk 7ff9406e1 |
| 7.8.5.5.12.15 | Identify matchOffer and strictHit with the actual cutoff, carry and unrank tests | — | @G7.2 | @G7.2 | @G7.2 | spend · 0 μG / −0 s / −1264945 B · extract exhausted_eq_lost in signer overlay, medium risk f0f84c77e |
| 7.8.5.5.12.17 | Derive the upper status from the answer and decode table | — | @G7.2 | @G7.2 | @G7.2 | spend · 0 μG / −0 s / +205 B · three offer pin corrections and diagnostics c93f8e18a |
| 7.8.5.5.12.17.3 | Check the stop condition on the actual division slice | — | @G7.2 | @G7.2 | @G7.2 | spend · 0 μG / −0 s / +487 B · five offer slice corrections and diagnostics 91f803db2 |
| 7.8.5.6.5.1.4.5 | Use the handler owner equality and ownerCutKept for the empty retry tail through PC 0x8ce8 | — | @G7.1 | @G7.1 | @G7.1 | spend · 0 μG / −0 s / +22 B · handler rewrite with diagnostics 856776f5b |
| 7.10.1.2 | Compare present candidate source bytes to 33554432 and count the excess | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −28946 B · short local names in S after command costs, medium risk 473068e5e |
| 7.10.1.4 | Isolate 44870440 bytes in SecurityClose2752 reached through SignLogComplete2752 | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −61469 B · additional spacing on S after W22 exclusions, medium risk 7eb87f6e8 |
| 7.10.1.7 | Deduplicate 146 cited modules and four roots against the unchanged security graph in the projected overlay | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −165649 B · additional signer spacing outside S, medium risk 7eb87f6e8 |
| 7.10.1.10 | Distinguish the two conditional security roots from the installed completeness supplier | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / 0 B · retain completeness for reader and certificate 090ff7f46 |
| 7.10.1.11 | Trace both upper consumers to recordBoundEvery and count the shared 6417812 bytes once | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / 0 B · upper proof already shared 090ff7f46 |
| 7.10.1.12 | Replace 58 signer modules with their surviving imports in 33 clients on the four-root projection | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −242769 B · four roots only, 227372 B if all cited, reprice headers and bundles 090ff7f46 |
| 7.10.1.13 | Group four-root suppliers into 117 groups after filtering 58 bypasses in the frozen order | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −69465 B · 117 groups after 7.10.1.12 5a457b65b |
| 7.10.1.14 | Screen 164 terminal theorem candidates in surviving modules with pinned client checks | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −49662 B · non-whitespace only before shorter names 5a457b65b |
| 7.10.1.15 | Reprice local opens in the 117 surviving groups after terminal pruning | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −39734 B · replaces 6888 B on 7.10.1.3 4ae463cd3 |
| 7.10.1.16 | Screen 4500 internal signer names after terminal pruning and cap credit per name | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −39163 B · internal names only 4ae463cd3 |
| 7.10.1.17 | Evaluate a common bounded carry at fromLeaf against installed word equality and rebuild scope | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / 0 B · decline model change for 9296 B gross 3cf2c5338 |
| 7.10.1.18 | Specialize tip_any and pair_idx to three existing scan interfaces | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −17873 B · mode and capacity specialization 4592acc71 |
| 7.10.1.19 | Project descendLogged to descendStamped and reorder its eight later dependencies | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −14018 B · remove private stamped induction 4592acc71 |
| 7.10.1.20 | Retire the single-capacity recovery loop while retaining the common helpers | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −9440 B · narrow LoopB only f03f53795 |
| 7.10.1.21 | Screen 198 more terminal proofs on the selected source per module excluding RetainedIssue | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −53318 B · one source per module after 7.10.1.14–16 f03f53795 |
| 7.10.1.22 | Estimate proof-local binder shortening on surviving signer sources | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −50138 B · local signer binders only 94d8a0238 |
| 7.10.1.23 | Bound the separate local binder saving on residual security sources | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −1901 B · residual S local binders 94d8a0238 |
| 7.10.1.24 | Remove redundant signer imports in the 117 surviving groups | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −7680 B · 640 transitive W imports on unsplit graph b6d3b3f5d |
| 7.10.1.25 | Remove redundant local imports inside the frozen 780 security groups | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −23016 B · 1918 projected S imports e31bbc6bd |
| 7.10.1.26 | Remove redundant imports across the signer and security boundary | — | @G7 | @G7 | @G7 | spend · 0 μG / −0 s / −3888 B · 324 W to B imports on unsplit graph e31bbc6bd |
| 7.10.2.3 | Sum 607 matching durations in the projected increment and count missing observations | — | @G7 | @G7 | @G7 | spend · 0 μG / −4.45 s / +6144 B · skip packed blocks before decoding signer windows, high timing risk 4ceeb2c18 |
| 7.10.2.4 | Price a common pointer induction over distinct lower and heap capacity schedules | — | @G7 | @G7 | @G7 | spend · 0 μG / −15.21 s / +2048 B · range induction pilot target only 4592acc71 |
| 7.10.2.5 | Measure partial signer proof cost beyond 117 launches on 823 matched service outputs | — | @G7 | @G7 | @G7 | spend · 0 μG / +4654.12 s / 0 B · wide partial CPU beyond group launches 91f803db2 |
| 7.10.2.6 | Split four signer groups to expose independent work on two workers | — | @G7 | @G7 | @G7 | spend · 0 μG / +23.04 s / +72 B · alternative before import pruning and header repricing b6d3b3f5d |
| 7.10.2.7 | Check 48 joint runs of affine prices for the TopAllowanceCheck pilot | — | @G7 | @G7 | @G7 | spend · 0 μG / −16.43 s / +6144 B · sensitivity only at 25% variable CPU d460cb516 |

Section 2 at `b338fc2e1` on `bramcohen/astra-w19-supplier` uses
ReaderPhysicalBudget2752. The 2,975.53 s figure is a sensitivity
scenario and 10 GiB is a ceiling. Reusing the traversal in 2.4.3
would avoid prospective duplication outside the inventory. It does
not shrink the bytes already counted.

The measure and nonce scenarios use ReaderMeasureBudget2752 at
`27e769f47` and NonceResources2752 at `3b62b5bfd`. Both use a
per-process ceiling, with serial time modeled before replay.
The saved setup in 5.10.2.3 can overlap other bundling changes.
For 6.1.3.2 the additional terminal calculation is outside the
broad rank model and assumes its rank and hot caps. The estimate
for pooling at seven still needs all-load verification.

SignerResourceTrade2752 at `bramcohen/w2-a5-census` `3e8401093`
prices 650 affine runs instead of 58,287 literal rows. Subtracting
16,384 B for a helper from 2,160,780 B gross gives 2,144,396 B
potential net savings. Charge once against the included literals
in the signer overlay. There is no timing sample for these 15
modules and the seconds are a sensitivity estimate. This does
not reduce the G7 target.

### G4–6 · serious source and time overrun

Book this as a serious item for the size and time trade review.
LowBillGates2752 at `bramcohen/astra-w17-census` `4cc52ca34`
compares the §6 scenarios with the eight terminal allocations.

| Group | Scenario B | Budget B | Excess B | Scenario serial s | Budget s | Excess s |
|---|---:|---:|---:|---:|---:|---:|
| G4 retained | 1818374 | 1048576 | 769798 | 65767 | 1400 | 64367 |
| G5 interior | 22533051 | 2097152 | 20435899 | 3920 | 2700 | 1220 |
| G6 late | 16177836 | 1572864 | 14604972 | 6000 | 2100 | 3900 |
| Combined | 40529261 | 4718592 | 35810669 | 75687 | 6200 | 69487 |

G5 and G6 account for 35040871 B of the excess. G4 includes
64453 s for the dense Walk broad rank proxy alone. Even if all
other groups cost zero, the displayed scenario requires at least
6974829 B of reduction to reach the inclusive source cap and at
least 37843.5 s on two fully occupied serial lanes before changes.
Treat the latter as a stress calculation assuming each interval
occupies one lane. The 7.2 GiB component scenario leaves aggregate
memory unresolved.

Do not add this view to S, C or H or deduct overlapping savings
twice. For each proposed change recompute the surviving path union
and affected jobs at the same revision. Record marginal bytes and
seconds against that union, including shared dependencies and
replacement proofs. Keep all thirteen §6.8 measurements pending
under [MeasurementProtocol](MeasurementProtocol2752.md).

### H · historical checks matched by source

Run [ResourceHistory2752.py](scripts/ResourceHistory2752.py) on the
queue builds directory, SNAPSHOTS and S sizes.tsv in that order. For the published sample append `--jobs JOBS`, one directory
name per line. The script verifies the 702-name digest and requires every
selected directory. Without that argument, jobs submitted before the cutoff
but finished later can enter the live sample. The optional --detail flag
writes per-module observations to standard error. The report SHA256
is `cb591c01cc353d5aa46ae33d343971826d80be65e12b9f870d843e0b4d563a20`.
The detail SHA256 is
`de2a9ec0c893e3cd85cccb407e78fcfa6240cbe494635e3567020801b85d7a46`.
Two runs reproduced the same report from 702 finished job directories
with timestamp before 20261230T220000. Compare the job list digest
on the first line before reusing the results.

H uses R's candidate inventories, splitting G3.1. It adds candidates
from the pinned main tree by S module name for G7.3, G8 and parts of
G9 after removing duplicates and using the script's pattern order.
This is a sample, with incomplete coverage even by name. Each log
needs a matching Git source blob. Take the fastest single successful
real time per module with an olean. Take maximum resident bytes even
on failures. Timings and peaks can come from different attempts.
The same source can have different imports after redirection. Queue
contention can dominate real time. Do not add H to C, R or a supplier
scenario. Only the final timed build can decide the gate.

The G8.3 name filter includes five Uniform2754ReplayVerified modules
costing 105.23 seconds. Even after removing them, the 81 names starting
with Verifier cost 19,436.65 seconds against the planned 400 seconds.
VerifierPathLoop2752 alone contributes 312.53 seconds. The next two
are VerifierForwardInputs at 308.39 and VerifierLayerCoverage at
307.49. This calls for a separate check of shared import and scheduling
cost before extrapolating. Historical prices do not imply corresponding
savings from changing the verifier proof.

| Group | Timed / candidates | Serial seconds | RSS count | Maximum GiB |
|---|---:|---:|---:|---:|
| G1.1.1 | 11/11 | 849.31 | 11 | 10.907 |
| G1.2.1 | 2/3 | 37.01 | 2 | 6.414 |
| G1.2.24 | 1/1 | 660.48 | 1 | 7.318 |
| G1.2.5 | 1/1 | 673.19 | 1 | 7.542 |
| G1.3.4 | 3/3 | 57.11 | 3 | 6.411 |
| G3.1.1 | 20/37 | 684.73 | 20 | 5.996 |
| G4.1 | 179/194 | 6142.23 | 179 | 7.733 |
| G4.2 | 3/182 | 156.10 | 3 | 7.306 |
| G5.1 | 42/115 | 3863.28 | 42 | 6.222 |
| G5.2 | 41/523 | 2244.04 | 41 | 8.930 |
| G6.3 | 1/6 | 170.89 | 1 | 7.273 |
| G7.1 | 53/444 | 2273.91 | 53 | 6.138 |
| G7.2 | 186/300 | 8748.42 | 190 | 6.868 |
| G7.3 | 9/94 | 296.96 | 9 | 6.401 |
| G8.1 | 3/104 | 159.44 | 3 | 8.387 |
| G8.2 | 6/20 | 140.21 | 6 | 5.946 |
| G8.3 | 86/260 | 19541.88 | 86 | 6.903 |
| G9.2 | 2/89 | 78.42 | 2 | 7.076 |
| G9.5 | 5/743 | 210.77 | 5 | 6.196 |
| G4 | 182/376 | 6298.33 | 182 | 7.733 |
| G8 | 95/384 | 19841.53 | 95 | 8.387 |

### Process cost in G8.3

Run the H script with --cpu. Standard error has group, module,
selected real seconds, user seconds and system seconds. Ties in
real time use the first matching job in sorted directory order.
The CPU report SHA256 is
`55cb93656c1da4ede18c5d3bc039ee1c13e96880a67b749ae2ffd717813da7f5`.
Selecting G8.3 names starting with Verifier gives all 81 observations.

| Real s | User s | System s | CPU s | CPU / real | Median CPU s |
|---:|---:|---:|---:|---:|---:|
| 19436.65 | 482.44 | 1458.17 | 1940.61 | 9.98% | 23.26 |

Even the hypothetical removal of every system second leaves 482.44
user seconds against 400. In a serial one-core model the sample
would still need to save at least 82.44 user seconds, before allowing
for other modules or replay. A different design can change both CPU
components. The gap between CPU and real time is not a saving to
credit to a mathematical change. The load and import observations
do not isolate the cost of individual declarations.

### Other planning scenarios

For the reader families without matched observations, use the
sensitivity test of ReaderPhysicalBudget2752 at `066dd48af`. Charge
694.29 / 21 seconds per separate file in R, before replay. For peak,
use the 6,438,633,472 B maximum SignMenu observation as a comparator,
with zero evidence of identical memory use. These are planning
proxies. Replace them with the current supplier's own model where
one exists. The scenarios overlap each other and H.

| Family | Files | Scenario s | Comparator GiB |
|---|---:|---:|---:|
| G3.1.2 | 53 | 1752.26 | 5.996 |
| G3.2 | 139 | 4595.54 | 5.996 |
| G3.3 | 215 | 7108.21 | 5.996 |
| G3.4 | 50 | 1653.07 | 5.996 |

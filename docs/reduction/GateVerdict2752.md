# Joint gate verdict at 2752

**The paper plan does not fit.** The optimistic source targets
now clear 32 MiB for the two roots alone by just 84573 B.
All missing suppliers must fit in that space or displace other code. The optimistic
partial workload exceeds ten hours before enforcing any memory
scheduling. No whole-verifier memory measurement exists. These are
estimates for one proposed design. No trade is authorized or validated
by this table.

| Gate | Best compatible scenario priced here | Gap to limit | Structural alternative and security price |
|---|---|---|---|
| Source ≤ 33554432 B | 33469859 B after S11, eighteen family targets and replacements below | **84573 B spare** before additional suppliers, forced splits and packaging | All cuts in this subtotal spend 0 μG. Start with shared Load and Alias29Check proofs, the two End rewrites and shared image literals. |
| Clean build, export and replay ≤ 36000 wall s on two CPUs | 113399.03 worker s, ideal 56699.51 wall s, partial workload only | **20699.51 s over** even with perfect overlap. With the six exclusive jobs below, approximately **24271.83 s over** in that scheduling model | Heavy total ≤ 713.49 μG and low changes within the direct balance below. New Product checks target 46574.514 CPU s less at 0 extra μG. |
| Group ≤ 24 GiB without swap | Six exclusive Product jobs, otherwise pairs. Historical Product process sums ≤ 19.924 GiB. With a hypothetical 4 GiB for all else, ≤ 23.924 GiB | **Unknown** on the whole verifier. Only 0.076 GiB modeled headroom with that allowance. Unrestricted top pair exceeds the gate by 7.442 GiB before sharing | Split scalar cells and FullLow shape checks, or serialize oversized jobs, 0 μG. A single verifier batch has unknown peak. |

The estimates condition on the same proof statements, the S11 case
selection and no slowdown from the source rewrites. The memory rule
has its own time line in the table. The future Product speedups are
excluded from all three verdicts. Neither the number of modeled cuts
nor their byte count implies any checking speedup.

## Running source balance

| Change from preceding row | B saved | B still over | Risk |
|---|---:|---:|---|
| S after windows and S1–11 in [TradeRanks](TradeRanks2752.md) | — | 10177472 | high |
| SourceStructure rows 1–3 and 5–20 | 8228000 | 1949472 | mixed, several high |
| Exact78 retained support after S6 | 1111862 | 837610 | medium |
| Fresh28 generalization after S9 | 468165 | 369445 | medium |
| [Image word sharing](ImageSharing2752.md) | 128000 | 241445 | medium |
| InteriorPackedFold after reserving the row 9 share | 93083 | 148362 | medium |
| Nine route folds replacing **all** of row 12 | 222582 | −74220 | high |
| Fixed salt layout | 10353 | −84573 | medium |

Use SourceStructure2752 at f5ee41038 on bramcohen/astra-w20-census.
Those twenty sensitivities total 9642000 B. Replace its **entire**
1414000 B row 4 with RimSupport2752 at 0a584f5b2 and RimSharedGrid2752
at c228d1101 on bramcohen/astra-w17-census. Keep the completed-34
route and the same retained entries. Do not add the Early34 alternative
to row 2. The step-reference estimate belongs inside row 1.
For InteriorPackedFold2752 at fb563383e reserve 18545 B of its
111628 B for the 15% already charged on 123628 B in row 9.
Allow another five worker seconds. If row 9 cannot be separated
by file, drop this incremental credit and the model misses by 8510 B.

RimRouteFold2752 at 20d0e7601 replaces the entire 576000 B Scale
estimate by 798582 B, retaining the old sorting and verification
checks and allowing 20 extra worker seconds. Do not also take the
half-size target on the remaining Scale files. ReaderSaltLayout2752
at 445934e31 replaces five SaltReader modules (21617 B in S) by
9216 B plus 2048 B for overlap. Exclude the same changes from the
Verif proposal. The negative balances mean space left in this
model. A single omitted supplier larger than the balance, after
its own cuts, would eliminate that margin. If the
other family targets all fail, the two End cuts and image sharing
alone leave 8469445 B over. The [window model](BundlePlan2752.md)
has 780 files and maximum 1917111 B. Recheck the 1000-entry limit
including directories and the 8 MiB individual limit after all merges.

### Changes outside that subtotal

Use a union of surviving modules with each replacement charged once.
If a supplier would add X bytes before a proposed saving y, the new
gap is the current gap plus X−y. It is incorrect to subtract y from
the current gap alone. The following figures are provisional and
are not stacked against the two roots.

| Additional scope | Direction | Saved B | Saved s | Risk and condition |
|---|---|---:|---:|---|
| Heavy and low choices in the time line | spend within separate balances | 139134 | included | high, needs the original rates and loops |
| Reader cached-only branches | spend 0 | 9300 | 0 | low, ReaderCachedCut2752 at 85b47ba45, exclude dead-code overlap |
| Reader owner and menu terminals | spend 0 | 69512 | 66 | medium, requires both sets, ReaderOwnerCut2752 at bc64d9474 |
| Reader F | spend 0 | 37998 | 99.18 | medium, requires both old and Forward paths |
| Reader W with adjusted G | spend 0 | 53515 | 1339 | high, scope feasibility and no bundle overlap |
| Nonce N9 beyond 5.10.2.3 | spend 0 | 66415 | 80 | medium, grouping and peak |
| Signer trace helper | spend 0 | 20414 | 0 | medium, five modules on four-root overlay, recheck families |

The proposed owner refusal split may avoid another 1264945 B
on the signer overlay. Neither that estimate nor the terminal
deletions count toward S. Recompute reachability jointly before
stacking them. F, W and G are ReaderMeasureBudget2752 at 57d173a97. Use G at
33458 B with W, replacing the 42912 B standalone estimate. The 526170 B
two-root helper estimate loses 94 of 99 modules to other consumers
in the larger overlay. Require a fresh closure before any credit.
The additional heavy and low source difference is 268230 − 4096
− 140000 + 15000 B. Its time saving is already in the worker total.

## Time and compatibility

Use NonceTimeGate2752 at 60eb660de on bramcohen/astra-w22-nonce.
The 589 successful Product names after pruning cost 83832.01 CPU s
including 5534.65 system. This is 5916.005 ideal wall seconds over
by itself. The failed ScalarCellsC and its required replacement get
zero time here. The 387 feasible substitutions on the three Product
columns supply no faster measured choice. Keep the 33-cell dispatch.

* G2 uses 13760 − 2137 = 11623 s. Use H221, omit 20 and the split
  and raise five cuts. The middle spill is included in the 1547711
  reversal. The quote is 109 × 4002 / 4379 plus
  (5801368 + 388974387 + 9278169 + 3 + 1547711 + 236771465 + 1320238)
  / 1048576, below 713.58. This spends margin for speed. For a net
  purchase from tight 624, [implicit 239](ImplicitSweep2752.md) with
  deletion 20 saves 1973 s instead, buying 10891 ticks without
  either reversal or raised cuts. Do not combine the two schedules.
* G4 direct and joint Walk use 2694.082932 s including residual fees.
  The increments 0.028091 and 0.924123373 consume part of the
  4.579066021 μG before weakening. G5 binary uses 3920 − 42.53485 s
  and G6 uses 6000 + 5040 s assuming the full D16 saving. Charge
  47 + 27.15 μG against the 296 difference at the direct balance
  lemma. This requires new handoffs. Keep these accounts separate
  from heavy. Neither late decoder nor split removal in G5 is added.
* G8.3 uses 798.36 − 460.80 − 120.11/81 − 3.61 worker seconds.
  If one batch fails memory, reprice it. Missing reader, signer,
  shared, export and replay work cannot be discounted below zero.

For the Product redesign let the four disjoint CPU bases be
53282.96, 16763.23, 5772.81 and 5534.65 for ordinary cells outside
StepG, StepG, scalar work and system respectively. Target 60%, 60%,
50% and 30% cuts via shared range checks and packed comparisons,
guard representatives with per-pair validation, the folded maximum
and reduced imports. Applying the percentages before rounding gives
46574.514 CPU s. The remaining family pilots have 1950 − 600 − 100 + 5 + 20 = 1275
extra seconds of ceilings. If all those ceilings are used and all
speed targets hold, only 3900.49 CPU seconds remain for omissions
and scheduling losses. Recompute the six exclusive durations after
the redesign. Leaving them unchanged costs 7144.63 idle CPU seconds
and already exhausts that allowance.

## Memory and replay

Run [GateVerdict2752.py](scripts/GateVerdict2752.py) with
`python3 -I -B`, the S sizes.tsv path and the lead build directory.
The queue TSV digest starts f8a9932d. The 0939db3a digest in
BundlePlan belongs to the grouping report. Use the raw log's
maximum resident set size in bytes. ScalarCellsD records 16982622208 B,
or 15.8163 GiB. The rounded peak_GB label cannot be read as decimal
gigabytes for this row.

For a two-worker schedule reserve the whole machine for each Product
job above 10 GiB. These are ScalarCellsA, B, D, E and FullLowShape4
and 5. For every other pair the sum is at most twice the largest
remaining peak. Take the maximum of this number and the largest
exclusive peak. This bounds the sum of simultaneous modeled process
peaks even if all pages are disjoint. The other 4 GiB must actually
cover the verifier, descendants and other resident charges. No such
measurement exists. No claim is made about an uncontrolled schedule.

Each exclusive worker second consumes both slots for one second.
With total W and exclusive work E, the two-slot capacity inequality
is 2T ≥ (W−E)+2E = W+E. It gives about 60271.83 seconds with historical
Product peaks and unchanged durations. Splitting jobs requires new
measurements of both work and peak. Use the [measurement protocol](MeasurementProtocol2752.md)
before declaring any gate passed.

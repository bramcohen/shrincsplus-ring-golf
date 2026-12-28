# Lean plan for the rebooked three-grid table

The [aligned allocation](ThreeGridAligned.md) covers a **subset** of the invoice. The first target is a kernel-checked statement about the transfers. The next is a bound on those cells under the physical hypotheses. The final budget still needs every remaining active cell.

## 1. Preserve the original invoice as input

Keep `tripleWord`, `readInterior`, `tripleTicks` and `reserveTicks` in [Invoice](../../src/Uniform2754ChainThreeInvoice.lean). The Python estimators parse the original literal lists. Editing the original list and rerunning the transfer against it would debit the same donor twice.

Build a small source module containing a total function on three natural indices returning an optional replacement tick count. Use the `move` records from [the checker](scripts/three_grid_aligned.py) to produce the 45 entries. Convert width 16, 32, 64 to index 0, 1, 2. Reject duplicate indices, unexpected original values, inactive cells and replacements ≥2^48. Include the generator with the source. The data module can depend only on natural numbers and options, so Invoice can import it without a cycle.

Define the revised tick count in Invoice by looking up the replacement at the three Fin values and falling back to `readInterior (tripleWord i) j k`. This avoids proving that bit shifts on a packed natural implement many simultaneous signed updates. The Python replayer independently checks that packed interpretation. Keep the existing `tripleWordSum` for the baseline.

## 2. Close conservation first

For each row prove the double sum of revised ticks over Fin 44 and Fin 3 equals `tripleTicks i`. Use the same `fin_cases i` and `decide +kernel` pattern as `tripleWordSum`. If reduction is expensive, split the eleven early rows into separate theorems and use the unchanged baseline for i≥11. Also prove agreement off the move list, in particular on every cell outside the 27-cell subset in rows 0–10. The predicate for that subset is active, i≤10, and either j mod 4 = 3 or 4≤j≤6.

Change the numerator in `tripleCell` to the revised natural and the sum rewrite in `tripleSum` to the revised sum theorem. Keep the rational denominator 2^32 and the types and proofs of `tripleCap`, `tripleBudget` and `pruneBudget`. Recheck `row` in Invoice and `aggregate`. Nonnegativity follows from the cast of the new natural. No reserve or prune debit funds a transfer.

Use the same revised `tripleCell` at **every** excess calculation. In particular [Grid.overrun](../../src/Uniform2754ChainThreeGrid.lean) takes the positive part per cell. A signed row inequality applied after the positive parts cannot recover savings in another cell. Audit the equivalent definitions in Book, Decide, Fold, LabelFold, Launch, Ledger, ProfilePrice, Project and RowBridge. Recheck concrete price lemmas that unfold the old constant.

## 3. Connect the prices

For each covered active triple prove two separate comparisons. First bound the weighted physical subtotal by an integer charge divided by 2^32. Then compare that integer to the revised booking. The second comparison is finite kernel arithmetic. The first needs proofs for the revised physical account and a certified numerical recurrence. Python output alone proves neither. The 297 charges and 45 edits have different purposes. Checking edits alone misses unchanged cells.

* Establish the first-use payment on subsets and carry through idle operations, with the [UnitReturn](Uniform2754WorkerThreeUnitReturn.md) rule for direct-run releases. Prove the inner average over the actual common target before applying the grid bound. The current zero-extended head cannot supply independent averages for the three roles.
* For longer prefixes establish the selected-witness comparison, the labelled exceptional pairing before inclusion and exclusion, the slot rates, the wider-owner correction at sites 15 and 16, and the tracked-outer and idle corrections where used. The short prefixes at cuts 4 and 8 avoid the return vectors.
* Certify the signed word identities exactly before rounding. Use nonnegative recurrence steps with integer ceiling inequalities at each mesh conversion. Check the degree and word boundaries, the named B admission count, the UnitReturn factor before merging D, the terminal values and the final tick ceiling. Split computation certificates by cut and row. Reuse verified suffix entries across widths.
* Derive the analogue of [byGrid](../../src/Uniform2754ChainThreeGrid.lean) for the revised opening and averaged cap. Show the overrun vanishes on the covered subset. Supply the remaining 45 cells in each early row and all 72 cells in each later row separately, then apply the existing reserve and debit bound.

## 4. Integration checks

Regenerate the proposed moves from the original words, verify the closure of every added module and check the kernel dependencies of the new conservation, coverage and aggregate theorems. A useful first build is the data module and Invoice with the revised sum, followed by the importers that use `tripleCell`. The physical and numerical certificates can then land in smaller pieces. This document proposes the port. No Lean source or trusted numerical result is added here.

## Proposed modules and effort

Use the existing `Uniform2754ChainThree` filename prefix. The names below omit that prefix. Figures are planning ranges for one contributor familiar with the codebase, in focused working days. They are estimates, with no Lean timing run. The existing Invoice, Grid, Trim and Opening modules have roughly 130–220 lines each. Separate the small price change from the much larger job of proving the prices.

| Module or revision | Result and reuse | Lean lines | Days |
|---|---|---:|---:|
| RebookData | Optional natural replacements at exactly the 45 changed triples, using the deterministic move order from the aligned replay | 60–100 | 0.25–0.5 |
| Invoice, in place | Import RebookData, define the revised count and prove its sum, change the two uses above, preserve the existing Invoice API | 20–60 | 0.25–0.75 |
| RebookAudit | Agreement outside the covered set, range checks, row conservation and comparison with a regenerated move list, reusing Invoice.active and readInterior | 60–140 | 0.5–1 |
| FirstUse | First appointment on every supported subset and idle carry, building on Opening, Trim and the physical archive and flow lemmas | 250–500 | 2–5 |
| TargetAverage | Preserve the common target average through trimming and charging using TargetBits, Trim, Book and Grid | 180–400 | 2–4 |
| ReturnCharge | Unit and possibly double releases, B/C/D charges and coefficient comparison before merging D using Step, Counts and the existing physical release lemmas | 250–500 | 2–5 |
| ReturnSlots and OuterCharge | Labelled exceptional pairing, slot vectors, witness erasure, held outer and idle comparison, reusing Slots, Trace, Words and Outer | 500–1,200 | 5–12 |
| PriceCheck and PriceSound | Executable integer recurrence with mesh rounding and refinement to rational prices. Reuse Decide, Fold, LabelFold and WordCount | 600–1,500 | 6–15 |
| PriceRows and Covered | Cut and row obligations, revised cap-to-subtotal bridge and zero overrun on the 297 cells, reusing RowBridge, Grid and Ledger | 200–500 | 2–5 |

**Table change only** about 140–300 Lean lines and 1–2.25 days plus the small move-to-source generator. The generator should read the checker output, verify its original-word fingerprint and emit deterministic source. Use a separate build of the changed Invoice and all its dependents before landing. No changes to the numerical cap, reserve or pruning allowance are part of this estimate.

**Through formal coverage of the subset** about 2,100–4,900 Lean lines and 20–49 contributor-days in total, excluding generated arithmetic payloads, full build runs, and the other cells. These ranges assume the paper inputs survive review. The numerical checker is the biggest schedule uncertainty. Before committing to a certificate format, measure one small row and the largest covered row at a single cut. Record source bytes, peak memory, kernel time and object size. If reduction dominates, split the row proof at word boundaries and share checked suffixes. No reliable overall kernel time or generated size follows from the Python runtime.

The dependency order is RebookData → Invoice → RebookAudit for the first landing. FirstUse and TargetAverage can start independently of that chain. ReturnCharge and ReturnSlots supply the rate inequalities to PriceSound. Only Covered needs the new prices, verified recurrence and physical arguments together.

## Parallel proof briefs for the 297 cells

Use the prefix above for new files. The short names in the **inputs** column refer to existing files in `src/` with that prefix unless written in full. Names in the **deliverable** column are proposals. The checks in [scripts](scripts/) specify the calculation to reproduce. Where the script supplies only a coefficient or enumeration, the physical inequality is a separate obligation. Use [UnitReturn §7](Uniform2754WorkerThreeUnitReturn.md) for the paper checks and their scope.

### Interface to freeze first

**PriceSpec** imports Invoice. Use the same namespace and indices as `paid`. Define `Covered` by the following conjunction and export its disjoint case split. The final theorem type is

```lean
∀ (i : Fin 25) (j : Fin 44) (k : Fin 3),
  active j k → i.val ≤ 10 →
  (j.val % 4 = 3 ∨ (4 ≤ j.val ∧ j.val ≤ 6)) →
  paid i j k ≤ tripleCell i j k
```

Check the domain against `three_grid_aligned.combined` and `three_grid_restarts.CELLS`. By `inRange`, j ≤ 27. At each i there is one (3,2), three widths at 7, fifteen cells at 11,15,19,23,27 and eight at 4,5,6 (omit (4,0)). These give 11 + 33 + 165 + 88. Write b = j+1 on aligned cells and b = 8 on the eight restarts. Width is 16·2^k, original count n = i+4, degree H = n+1. Distinguish the smaller owner count i+1 in the date-3 calculation.

Agree on an exact rational price `quote i j k` in weighted invoice units, including all prefix, suffix and terminal factors once. Build it from finite sums in the modules below. Physical workers target `paid ≤ quote`. Arithmetic workers target `quote * 2^32 ≤ (ticks : ℚ)` and `ticks ≤ rebookedTicks i j k`. Only the last comparison depends on the new allocation. Make intermediate theorems parametric in the continuation with explicit nonnegativity and any further hypotheses they use. Instantiate every such hypothesis in the final theorem. Keep separate indices for the target, the labelled prefix, the suffix census (k,A,B,C,D) and the named B count ℓ ∈ {0,1,2,3}. Here census k counts centers, independently of the width index.

Script abbreviations below are A = [aligned](scripts/three_grid_aligned.py), M = [rebooking](scripts/three_grid_rebooking.py), F = [FirstUse](scripts/Uniform2754WorkerThreeFirstUse.py), U = [UnitReturn](scripts/Uniform2754WorkerThreeUnitReturn.py), R = [Restarts](scripts/Uniform2754WorkerThreeRestarts.py). Other script names omit `three_grid_` and the extension.

### Physical comparisons common to both paths

| Deliverable and statement | Inputs on main | Defining check or coefficient |
|---|---|---|
| **FirstUse**. For every subset supporting one label, a common-site bound at the first admissible appointment suffices to pay the backward lane. Carry the certificate through idle words, create a ready account on a mark, and pay cardinality on a never-selected idle label. Expose the direct case to ReleaseTrace. | Opening.foldEq, Trim.trimLocal, Uniform2754ChainRepairPhysicalFlow, PhysicalStored and PhysicalTelescope (same repair prefix), Uniform2754ChainRepairSettlement | F.destinations, hits, check_sites, check_caps and opening. [First use §1](Uniform2754WorkerThreeFirstUse.md) supplies the induction. |
| **ReleaseSites**. From an off-center direct exit at u with actual radius one or two prove minimum gaps 10 or 9. Relative to exit mass, B,C cost at most 1/1024 or 1/512 respectively and D at most 1/2048. Prove the terminal input on runs, guards and stamps, including clamping at 44. | Alias29ContactsPairSegment, Alias29ContactsPairChoice, Alias29PinPrice, Uniform2754ChainRepairDepart and Uniform2754ChainRepairInput | U.check_gaps and F.destinations. Use the marker-date premise. A bound on arbitrary terminal sites would be too strong. |
| **ReleaseTrace**. Induct on the suffix with either a ready reserve or a FirstUse certificate. A direct step installs ReleaseSites on the next subset. Bound the terminal payment by the opening allowance times the product of the revised rates. Keep the old transition at 32. | First two results, Uniform2754ChainRepairPhysicalRunLe, PhysicalMarkLe, PhysicalPoolRule, PhysicalTelescope | U.ordinary and U.suffix. [UnitReturn §2](Uniform2754WorkerThreeUnitReturn.md) gives the two induction cases. |
| **TargetAverage**. Rewrite the trimmed cost as a head average of an inner suffix average. For fixed support and rank code replace the named contribution by the mean of the product on one shared continuation. Zero out empty supports. At b=8 integrate the remaining 12−δ bits before the δ = 7−j bits in the head at fixed prefix. | TargetBits.splitTape and avgProd, Trim.costEq, Prune, ProfilePrice.priceEq, Grid.gridEq | F.profile and named, R.profiles and named. Preserve the carrier split below through both means. |
| **NamedPrice**. Bound the joint polynomial coefficient for each lane count and shape after TargetAverage. Use shape 2 at 4, the terminal floor at 24 (lag two needs 2/2048 at 36), and the separate near accounts at 28. | Pins, Grant, Imposed, Opening, Outer, TargetAverage and FirstUse | A.fourth, F.named, M.names, pairs.roles. Prove the zero D support test at 28 in the suffix calculation before using the reduced polynomial. |

### Prefix comparisons

| Deliverable and statement | Inputs on main | Defining check or coefficient |
|---|---|---|
| **ShortPrefix**. Bound the aligned end census by the one-word owner mixture at 4 or the two-word prefix at 8. Show that no exceptional return vector is needed. | Words.choicesMem, Slots.Holds.inRow, Trace.Holds.sliced, Step, Carrier | A.early and short, restarts.matrix and prefix. Keep the extra center and the width-64 owner denominator at 4. |
| **CarrierSplit**. For dates 4–6 partition the second word by empty versus nonempty carrier send mask. Retain half weight in each part. For near generation one average over the corresponding 2048 targets, for generation zero over all 4096 in both parts. | Imposed, Pins, Grant, Carrier, Restart, TargetAverage | R.check_delay, check_profiles, matrices and settle. Check the two linear B coefficients 49/2048 and 33/2048 at (j,k) = (6,0). |
| **RestartExtra**. Bound each permitted extra marker after the preceding exit or different owner. Establish the date premise before applying ReleaseSites, and include the first-use multiplier once. Sum over the actual atom fractions in each carrier part. | Atoms, Restart, Outer, CarrierSplit, FirstUse and ReleaseSites | U.site_price, extra and report with R.price. Use U's revised rates throughout. |
| **Witness**. On a labelled prefix choose the least covering original for an inner child. Bound the selected witness contribution after projecting away unused choices. Preserve the two classes of nonsilent aliases and the silent exit credit. | Trace.lookActual and Holds.sliced, Slots.Holds.scheduleEq, Words.Holds.record, Step | pairs.paths_at, witness and atoms. See [Changes §§5–7](ThreeGridChanges.md). |
| **PairReturn**. At fixed target and ranks compare the positive sum over exceptional singleton sends and visits with the two-unit allowance. Process sources in increasing order. Prove erasure, reinsertion multiplicity and the idle loss for each translated cut that uses the comparison. | Witness, Trace, Slots, Outer and the insertion inequalities in [Outer](ThreeGridOuter.md) | pairs.mat and slots.matrix use the resulting weights. [Return rate §3](ThreeGridReturnRate.md) and [Large pairing](ThreeGridLargePairing.md) give the argument. No pointwise two-unit lemma is available. |
| **ReturnSlots**. After PairReturn bound the five alias positions by X=(2,2,2,2,1), Y=(0,0,0,2,2). Use alias time even for delayed alignment. For width index k>0 account for first double release at 8−k by enlarging selected terms for reachable sites 17−k through 16. | Slots.originalEq and Holds.restartedEq, Step.departure, Outer, Witness and PairReturn | slots.terms and evolve, A.variants and widen, outer.selected. Verify domination for the modified word at 4 and count affected slots separately for d=12,16. |
| **OuterCharge**. Bound the old and young unused or released owners by their four closing rates. For i=10, width 16 and b≥16 partition by the held outer, price reinsertion and justify each idle correction on the untouched population. All other long cases use the unsplit calculation. | Outer, Opening, Trace, Uniform2754CompleteIdleBins, ReturnSlots | M.opening, split and charge, outer.step, idle_rebate.idle_cap and A.one. Retain the held date until settlement. |

The long path covers b=12,16,20,24,28. Carry the selected witness and actual labels up to the positive pairing. Only then collapse to counts or expand signed rank tests. In particular the width-16 paper check for b=20,24,28 does not settle the other widths or cuts. Record the exact scope of each lemma and keep any missing cases visible in the final case split.

### Suffix and numerical proofs

Use `Uniform2754HighSourceRolling` as the filename prefix for the existing Block, Pools, Physical and Recurrence inputs in this table. The new files still use the Three prefix.

| Deliverable and statement | Inputs on main | Defining check or coefficient |
|---|---|---|
| **ReturnFactor**. Let t be direct departures, a fresh, r marked and v chosen from D. For max(0,v−r) ≤ z ≤ min(t,v), bound (3/4)^z · 2^(−max(0,t−a−z)) by its value at d = min(v,max(t−a,v−r,0)). Prove the exponent bound 2d+max(0,t−a−d) ≤ 2t. | Block.admissible and release for the parameter interpretation. The scalar lemma can start independently. | U.powers, factor and check_factors. Split the ratio at t−a as in [§3](Uniform2754WorkerThreeUnitReturn.md). |
| **ReturnCharge**. At fixed shape and choices j,u,v from B,C,D, multiply the old release coefficient by ReturnFactor with t = j+u+v−r. Prove domination of the sum over compatible assignments before merging the D choices. Preserve the original census update. | ReleaseTrace, Uniform2754ChainRepairPhysicalColors and PhysicalBody, Block.advance, Pools.splitFee and merged, Physical.rollPhysical | U.reference is the unoptimized sum. For word 32 use exact.roll without this improvement. |
| **WordSupply**. Bound the mass in each shape by the rank, marker and routing sum at policy parameter 1/2. On the first aligned transition with ℓ named B labels prove m−e ≥ ℓ. Leave later transitions and the eight restart cases unrestricted. | Step, Counts, WordCount.splitOff and choicesCard, LabelFold, Block.valid | exact.ranks, marks and supply with stopping.chosen. A.unit_tables filters shape (k,a,m,e,r) before the first roll. |
| **SuffixBound**. Prove the terminal support (k,0,h,0,0) at 36, take the original step at 32, then induct backwards by four through the requested cut using the new nonnegative operator. Supply all four ℓ tables at a cut, feeding only ℓ=0 into the preceding step. | WordSupply, ReturnCharge, Recurrence.entryNN and rollMono as the old pattern | exact.tables, U.suffix, A.unit_tables and the D assertion in A.replay. Share results by H and cut across widths. |
| **WordMatrix**. Prove equality of each signed word expansion to its labelled count with the specified boundary masks. Convert to nonnegative entries before any upper rounding. Prove absent entries zero and establish the fallback factor 2^(b+c) when the two slot multiplicities sum to more than two. | Words, Trace, WordCount, Witness, PairReturn, ReturnSlots | words.cpp and pairs.cpp via restarts.matrix, pairs.mat and slots.evolve. Check ordinary, direct-only and slot variants separately. |
| **PriceCheck**. Implement the integer evaluator and prove that each accepted quotient c with positive denominator d and numerator p ≥ 0 satisfies p ≤ c·d. Prove all degree truncations, sparse omissions and natural shift bounds. | Decide.cost_eq and subtotal_eq, LabelFold.shapeSubtotal_eq for refinement patterns | U.shift_rows and roll against U.reference. Use denominator scale·3^H·2^(11H), shift 11H−9t−2d−rest. Compare H=5 at every cut. |
| **PriceSound**. Lift the step comparison to suffix and prefix tables on the mesh S=2^240. Prove the closing sum upper bound by induction on remaining owners, including multinomial factors, held date and sampling normalization. | PriceCheck, WordMatrix, SuffixBound, Grid.factorEq, ProfilePrice.chargeEq | A.short, R.scaled and settle, M.opening and charge. For M.charge the factor outside the integer sum is weight·unit_cap·perm(n,3)/(2048³·S²). |
| **PhysicalPrice**. Compose the prefix and suffix inequalities through settlement to get paid ≤ quote on each of the four disjoint cases. State the comparison after the common-target mean and before the final tick ceiling. | TargetAverage, NamedPrice, SuffixBound and the relevant prefix results, Trim.costEq, Book, ProfilePrice and Grid | A.one dispatches the aligned cases. U.report uses R.price for the restarts. Show that each normalization in the scripts agrees with Invoice.weight and the role sum. |
| **PriceRows**. For every covered triple produce checked ticks bounding the scaled quote and bounded by the revised natural. Split payloads by H and cut. Include all 252 unchanged cells and all 45 moves. | PriceSound, Invoice and RebookAudit | A.output, U.report, A.combined and transfer. On restarts round the sum of parts once. The separately rounded diagnostics can exceed that value. |
| **Covered**. Combine PhysicalPrice and PriceRows by transitivity, cast the tick inequality and divide by positive 2^32. Deduce max 0 (paid − tripleCell) = 0 on the subset. | Invoice.paid and tripleCell, RowBridge, Grid.overrun and Ledger for comparison with the existing route | Check the 27 keys per row against A.combined, with the [combined allocation](ThreeGridAligned.md) totals as regression checks. |

### Handoffs and acceptance

Start FirstUse, ReleaseSites, TargetAverage, Witness, ReturnFactor and the integer quotient lemmas independently. Agree on the exact shape, lane and census types before starting the table refinements. Use the rational reference sum as the interface between ReturnCharge and PriceCheck. This lets the arithmetic proof proceed while the physical proof is under review. For each prefix deliver a bound against the same nonnegative suffix function used by settlement. Prove the closing comparison for that function before substituting the checked table.

Pilot H=5 and H=15 at b=8 with both carrier parts. Then test b=24 at H=15 for the terminal floor, widened slots and held outer on their respective widths. Run [the aligned reproduction](ThreeGridAligned.md#reproduction) for the full regression. Commit any Lean source generator and its inputs alongside the sources. A successful replay or a table of quoted integers cannot discharge a physical premise.

The final theorem must have only the displayed domain hypotheses. To use it in Invoice, take extra zero there and supply coverage and omissions on the complement separately. If using a revised subtotal, prove its own upper comparison and zero excess before taking positive parts. The result for paid alone gives no upper bound on the original Grid.gridSum.

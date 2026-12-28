# Lean plan for the rebooked three-grid table

The [aligned allocation](ThreeGridAligned.md) covers a **subset** of the invoice. The first target is a kernel-checked statement about the transfers. The next is a bound on those cells under the physical hypotheses. The final budget still needs every remaining active cell.

## Current table implementation

[RebookData](../../src/Uniform2754ChainThreeRebookData.lean) gives the 45 move entries from [the allocation input](../../data/three_rebook_moves.csv). Each entry stores the original tick count, quoted charge and revised allowance. [Invoice](../../src/Uniform2754ChainThreeInvoice.lean) now uses `rebookedTicks` for `tripleCell`. Its original words remain the replay input. The new sum theorem checks the same row totals. [RebookAudit](../../src/Uniform2754ChainThreeRebookAudit.lean) checks the old values, scope, widths of replacements and comparisons against the recorded integers. It proves that other cells have their original allowance. The physical upper bounds remain separate.

Run `python3 -IB generators/three_rebook.py --check` from the root. Append `--moves FILE` to compare with a fresh [aligned allocation](ThreeGridAligned.md) replay. Without `--check` the generator writes the data module. The CSV has one row per changed cell and uses actual widths. The generator reads the original invoice literals, verifies every original entry and row sum after packing and uses width indices in the Lean output. The audit module and the data module are both listed in the Lake library.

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

Regenerate the proposed moves from the original words, verify the closure of every added module and check the kernel dependencies of the new conservation, coverage and aggregate theorems. A useful first build is the data module and Invoice with the revised sum, followed by the importers that use `tripleCell`. The physical and numerical certificates can then land in smaller pieces. The table edit does not discharge the physical or numerical certificate obligations.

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

**Table change only** about 140–300 Lean lines and 1–2.25 days plus the small move-to-source generator. The generator checks the original tick counts and can verify the complete move list against the checker output. Use a separate build of the changed Invoice and all its dependents before landing. No changes to the numerical cap, reserve or pruning allowance are part of this estimate.

**Through formal coverage of the subset** about 2,100–4,900 Lean lines and 20–49 contributor-days in total, excluding generated arithmetic payloads, full build runs, and the other cells. These ranges assume the paper inputs survive review. The numerical checker is the biggest schedule uncertainty. Before committing to a certificate format, measure one small row and the largest covered row at a single cut. Record source bytes, peak memory, kernel time and object size. If reduction dominates, split the row proof at word boundaries and share checked suffixes. No reliable overall kernel time or generated size follows from the Python runtime.

The dependency order is RebookData → Invoice → RebookAudit for the first landing. FirstUse and TargetAverage can start independently of that chain. ReturnCharge and ReturnSlots supply the rate inequalities to PriceSound. Only Covered needs the new prices, verified recurrence and physical arguments together.

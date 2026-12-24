# S9 retained layers and rim audit

All figures are unscaled millionths. A lower price leaves more room. D2A is the historical name for the shared arithmetic, which feeds both D1 and the ordinary retained layers. The retained layers are physical indices 28 through 31. D2B covers all other 40 indices.

## Current calculation

Run `python3 -B Uniform2754ChainRimForecast.py` in this folder. Replay on 2026-12-15 matched all 159 active positive-part coefficients using the Lean witness independently of the formula in uniform2754_ordered_newton.py. The D2A comparison is exact in Lean.

| Component | Conditional estimate |
|---|---:|
| Retained direct unscreened through 25 activations per word | 1079.448374 |
| Duties including their own historical tail proxy | 62.231201 |
| Truncation at 26 charged once | 0.123000 |
| Retained ordinary total | 1141.802574 |
| Outside using current OutsideTripleForecast | 2501.061374 |
| D2 combined | 3642.863948 |
| S9 pool for D1 and D2 | 6237.839729 |

At D1 2190.305 there is 404.671 room. At D1 2439.282 there is 155.694. At D1 2732.58277 the forecast is short 137.607. The alternative stress proxy for duties and tails costs another 9.998. These forecasts have no status as certified upper bounds.

Uniform2754ChainRimUnscreened.txt contains the all-band numerical estimate. The C++ evaluation sums all direct bands at once. In exact arithmetic the masks have nonnegative mass, so splitting by maximum load can be omitted in this diagnostic. The code evaluates the signed mask differences in floating point and clips numerical negatives. This leaves a formal obligation to prove the signs or control the rounding before using the result in Lean.

The previous screened ≤3 replay, retained in Uniform2754ChainRimForecast.txt, was 1076.770207. Including all three bands adds 2.678167; the old direct tail proxy already charged 1.879634. Only 0.798532 is new. The unscreened run agreed with a 1e−15 screen at every printed digit for every load. At load 28 it took 37.6 seconds with 2.25 GB peak RSS, 234,641 prefix states, 6,106,516 grouped terminal rows and 70,374,320 projections before the last mask contraction. Arithmetic costs are too high to check every row by unrolling in Lean.

To regenerate the unscreened estimate, run from this directory with policy and padding override variables unset. Each line after the estimate marker lists load, maximum activations, screen, ordinary short, extra-owner short, ordinary long, extra-owner long, and total. The two extra-owner columns count four or more fresh labels. Short means at most twelve early and twelve late labels.

```sh
python3 -B Uniform2754ChainRimInput.py /tmp/rim-input
clang++ -std=c++20 -O3 -march=native Uniform2754ChainRimFull.cpp -o /tmp/rim-full
for q in $(seq 3 28)
do
  /tmp/rim-full "$q" 25 0 /tmp/rim-input || exit 1
done > /tmp/rim-replay
python3 -B Uniform2754ChainRimForecast.py /tmp/rim-replay
```

Older D2 projections of 3362.788523 include only 2237.479111 outside. Replace that number with 2501.061374, an increase of 263.582263. The signed ledger instead compares to 2237.610, giving delta 263.451374. Use exactly one convention. The 824 figure from the outside note is neither an extra allowance in the S9 ledger nor a separate cost. The earlier room 684.746 assumed old outside.

## Pricing checks

Run `python3 -B Uniform2754ChainRimCell.py`. The exact fraction version of the numerical kernel matched the explicit sum over labelled owner assignments for all 48 small synthetic tests. Another 114,193 entries sampled from the actual precontraction in `uniform2754_d2_sweep.kernel` agreed with the corresponding exact fractions to within a relative difference of 6.64e−16. These are tests of the numerical implementation, not a bound on accumulated rounding error.

The exact Lean cell is `ChainRim.evaluate` in Uniform2754ChainRimDuplex.lean. Its parameters are early and late menu lengths, counts of common, extra, dark, and recent dark labels, the active count, the eight bucket counts with scalar weights and recent flags, early coefficients by true degree and late coefficients by fresh count and true degree. `canonicalBound` suffices to replace an entire Calculated obligation by a comparison against a chosen evaluation. `canonicalLift` also allows a larger class payment and the all-age-six dormant estimate. `directByPrice` consumes the grouped Arithmetic obligation for all direct rows. `paidDuty` handles an individual duty row under domain assumptions on both entrance stages.

## Checked interfaces

- [x] `Uniform2754RimArithmeticFusionCompleted34.lean` already proves MixedUpper through degree 34 and exact signed input numerators for c < 6, c+h ≤ 28. The older RimArithmeticStatus.md is superseded.
- [x] ChainRimBridge, Accepted. `Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.finalPrice` and `rowEq` replace the terminal difference calculation. Each row step takes f[i+1] − 256 f[i] before clipping, with denominator (1020 × 32400²)^79. Clipping at intermediate steps or using one-sided inputs would change the result.
- [x] ChainRimPanel, Direct. `terminalBest` handles feasible assignments, including a free last role and overlaps. It changes the price before contraction, avoiding assumptions on inaccessible degrees in expanded sums. `direct` turns `Audit` into the original Direct.
- [x] ChainRimGuide. Concrete candidate `guide` selects a common table by load and first loss d. Regenerate via Uniform2754ChainRimGuide.py then audit via Uniform2754ChainRimGuideAudit.py. 166,896 initial and 212,662 later optimizer choices matched the screened replay. This tests the move choices only.
- [x] ChainRimRoles, Shared. Factor the physical palette into two owner menus. Reusing a selected label multiplies the first true component by the late menu sum, and a first label has unit multiplier.
- [x] ChainRimLoss, Ledger. `...PhysicalSum.Bands.Cohorts.ChainRim.lossBill` proves the induction remaining in the older ProbePickBandsLoss draft and integrates all roots including the empty set. `signed` gives exactly the last signed pooled numerical premise of `fundedSignedArchive`, conditional on Direct, Due and the joint price.

## Remaining Direct work

1. [x] ChainRimOwners finishes the role split into unused, initial, early, late and overlapping tickets.
2. [x] ChainRimRates, Release, Premium and Starts bound the direct common, age-six and fresh owner rates. The age-six and fresh estimates include radius-four tags on the duty path. SmallDueOuter handles the other duty cases.
3. [x] ChainRimFees, Starts, Tariff and Vacant reduce all selected and unselected roles to explicit finite ticket menus. ChainRimOrder verifies the 12 initial, 104 late, 170 earlier, 256 unselected and the high-degree reserves for the given schedule. The grouped lookup arithmetic of these menus is still needed in item 5.
4a. [x] ChainRimOrder, Seat and Plans construct a booking permutation for any certified layout of the physical labels and combine these permutations across all panels. The input to fromSeats is one LocalPlan for each feasible fresh subset and repeat count. These choices can be made independently because the subset and repeat count are uniquely recovered from the named row.

4b. [x] ChainRimPopulation.counts proves the sizes of the common and extra pools for every positive direct trajectory.

4c. [x] ChainRimGroups, Scalar, Layout, Receipt and Assign. For two owner embeddings the head, idle, early and late ordering can be constructed from any ordering of the two menus. The scalar is exactly the product on the distinct selected common labels times the true fees of the shared earlier labels. Unselected labels and fresh-only labels pay no separate scalar. Their prices are in their menu vectors. ChainRimLabels and Cases prove the physical embeddings recover all shared and unselected labels.

4d. [x] ChainRimUnit, Late and Early prove the physical seat from the early menus, late menus, and rates for any nonempty ticket product. ChainRimIdle verifies the exact subtraction of common and extra labels from the dormant pool, including their weighted sums.

4e. [x] ChainRimDormant, Local, Reach, None, Board and Buckets. Proved grouping by eight classes (base 1, 2, 4, 8 crossed with a zero/one indicator). No proof of symmetry for an arbitrary scored function is needed. Reachability ensures scores are fixed by positions in the menu, with an exact fallback on other score maps. Empty menus pay zero. Both paidPlain and paidDuty consume the same Priced check with different fresh weights.

4f. [x] ChainRimDuplex replaces the sum over fresh subsets by a degree-by-degree recurrence, using the two choices of price for each position. ChainRimLift, Compare and More allow a simultaneous increase of start costs and of the dormant indicator at age six. The latter is needed because the screened calculation treats all age-six labels as recent, including the slot with a provably smaller exact fee.

4g. [x] ChainRimLists, Pure, Run and Cells. A numerical Cell supplies exactly the common pool block counts, load, fresh, dark, recent and active counts, radius, slot debits, live limit and withheld amount. PackedRow.directByCell and dutyCell reduce both paths to at most 16 mask checks per such cell. They already include the score and menu recursion mathematically, with the 12-unit exception assigned to the final late ticket.

4h. [x] ChainRimAges proves PackedRow.validated, an unconditional proof of Direct for the concrete guide and PackedRow.candidate. The terminal formula uses the exact age-six and marked age-six counts after subtracting the last word's hits. For ages five and four, it uses capped upper counts and extends the labels to fill the selected counts, including promotions needed for marks. In particular this matches the controller's deliberate omission of some old tag losses. There is no proof obligation left over physical histories on the direct route.
5a. [x] Diagnostic integer recurrence in Uniform2754ChainRimPrice.py. The unit is 2^160 per polynomial with one additional factor of 1024 per ticket. Kept all possible overlaps and fresh counts up to q. Compared 64,887 nonzero initial and late coefficients with the screened legacy calculation at q = 3, 8, 14. Max relative difference 8.2e−16. Fifteen synthetic paired-mask checks up to q = 28 had rounding intervals narrower than 3e−51 relative when positive. These are diagnostics for matching the recurrence, not totals or proof credits.

5b. [x] The numerical model in Uniform2754ChainRimFull.cpp prices all panels, the score and menu recursion, and aggregates them by exact mask and seven counts. All retained activation counts are included.

5c. [ ] Formalize the contraction from the mask and menu recursion to nonnegative polynomial coefficients. Certify enough coefficient values to close the total estimate.
6. [ ] Prove numerical upper bounds on directEstimate with the existing tagged transition majorant, handling 3 widths, 26 loads and 4 retained positions. Account for 1e−10 screening or eliminate it. Rounded interval checks remain open.

## Remaining Due work

1. [x] SmallDueLedger.viaSeven proves the unclipped paired transition comparison after the first duty, retaining mask eligibility and the distinction between muted and plain. Before it use the seven-count recursion already integrated by lossBill.
2. [x] PackedRow.dutyCell adapts the cell reduction to fresh radius four and general charge classes, including radius four with the mark set. This proves a conditional menu comparison. The actual numerical inequalities still belong to items 4 and 5.
3. [x] SmallDueLedger.viaSeven bounds the first nonempty loss at words 0–6 conditional on terminal checks. Use the retained paid continuation after each. At word 7, retain the incoming edge and the actual Partial.due mask for the last two steps.
4. [ ] Conditional on SmallDueSeal.MenuChecks, dutyMenus supplies one LossDeck E, using band 3 at word seven and band 4 otherwise. The complement band vanishes identically by noDemand. Verify Due for every Well state.
5. [ ] Evaluate both lossRate tables. Replace historical duty proxies by those upper bounds. Prove the pooled comparison with D1 and the actual outside delta, including the single truncation fee.

The new files do not produce a standalone final retained numerical ceiling. No outside projections have been booked. No submission, board edits or git operations are involved.

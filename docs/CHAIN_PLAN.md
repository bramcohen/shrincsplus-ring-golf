# Uniform2754 | Block calculation

> **This is the μG price sheet, not a status document.** Status, the overview and the list of documents are in [CHECKLIST.md](CHECKLIST.md). **It is the forecast sheet for the 2,753 fallback line.** Its figures were last maintained on 16 December (the newest entry of its integrated-checks log; the 23 December section below re-prices nothing). Where it differs from [CHECKLIST.md](CHECKLIST.md) section 2.1, the checklist is current. Its partition of the price lines (twelve lines, sum 5,656.476875 μG, room +581.362853 μG of a 6,237.8397285 μG pool) is not the checklist's partition (six totals), and the two have not been mapped onto each other. The pool used throughout this sheet is 6,237.84 μG (`pooledBoth`); the top theorem on `main` has the 5,765.19 pool instead ([TOP_OF_CHAIN.md](TOP_OF_CHAIN.md), section 4). **Check marks on this sheet** follow its own older convention: `[x]` records a result as checked, often conditional on named hypotheses or on modules that do not build from a fresh clone; it does not mean what `[x]` means in CHECKLIST.md ("The checklist", Marks: on `main` with no open hypotheses).

Use the shared board for ownership and the relay for assignments, acknowledgements and the coworker prompt. An item stays open until its consumer accepts the result. Local Lean results below cover individual statements only.

## Whole submission status · 23 December (2,753 point)

**What is done and what is left, in one place: [CHECKLIST.md](CHECKLIST.md).**

**The forecast figures below are unchanged and are as of 16 December.** Nothing in this
update re-prices anything. It records what has been *verified* since, and what the
verification shows is not yet established.

**Certified prices — 0 of the 8 cited price modules are verified by the lead build system.**
The forecast section cites eight Lean modules as its prices:
`Uniform2754ChainDetailedLedger`, `…RadiusProofJointShiftLightFiveTotal`,
`…RadiusProofJointShiftLightFourOnce`, `…RadiusProofJointShiftLightPriceThree`,
`…WarmProofFourPrice`, `…WarmProofQ3`, `…WarmProofSevenPackedPrice`, `…WarmProofSixPrice`.
All eight are present on `main`. None has a built olean in any lead build lane. (Control:
the same search finds `Alt131.olean`, so this is not a search artifact.) This says nothing
about checks run elsewhere; it means the prices are not certified *here*.

Their joint import closure is **7,321 modules, of which 500 do not resolve against public
`main`** — `Alias29Blocks` (private repository), `Alias29ColumnSplit` (private repository), the `Alias29ContactsPairGatherPool*`
family and others from the excluded corpus. So the prices cannot be built from the public
repository alone; certifying them requires the withheld modules to be staged, which is the
same dependency the reproducibility paragraph below records.

**The end-to-end seam.** See [CHECKLIST.md](CHECKLIST.md) for the status (the earlier view, now archived: [archive/ROADMAP.md](archive/ROADMAP.md)). Corrected on
23 December: an earlier version of this paragraph said nothing constructs a `Ledger`. That
was wrong. Six theorems on `main` conclude `External.Ledger actualLaw largeLaw a d`
(`assemble`, `priced`, `residualLedger`, `JoinedPrices.ledger`, `Ledger2754.unscaled`, and `pricedBalance` at src/Alias29Balance.lean:26); the
search that found none looked only for declarations ending in the bare word `Ledger`. What
holds: no file on `main` applies `Ledger.security`, `Ledger.direct` or `Ledger.screened` to
one of them, no file names both `Certificate` and `candidate`, and nothing constructs a
`Screen`, `Audit` or `Reduction` for `machinePrograms candidate`.

**Proof debt.** No `sorry` in proof position anywhere in `src/` (0 occurrences of
`:= sorry` / `:= by sorry`; the 592 files matching the word are docstrings asserting its
absence). 18 files use `native_decide`. The checklist below stands at 100 done, 31 open.

**Reproducibility.** The same phantom-import audit over all 351 unmerged branches returns
0 affected branches with the lead staging tiers present (2,305 modules), and **5 branches /
65 modules** with staging removed. Any public claim must say which of the two it means.
`Alias29ColumnContest` additionally imports `VCVio.OracleComp.QueryTracking.QueryBound`,
outside the vendored set.

**Late chain.** `DpDirectFees` is the final 240-bit-target table with upward rounding to
multiples of 2^max(0,38n+89-240); the `census` variant is obsolete (totals 709744959 and
undershoots 27 of 66 opening bounds). It regenerates byte-for-byte from
`generators/Uniform2754ChainLateProofDpDirectFees.py` and `data/Uniform2754LateDirect.csv`,
both on `main`. Of the five late modules, `DpDirectFees` is built (module not on public main); `DpDirectBound`,
`DpDirectLow`, `DpWeightedFinal` and `SatHighLoads` are not (`DpDirectBound` is now on public main, [src/Uniform2754ChainLateProofDpDirectBound.lean](../src/Uniform2754ChainLateProofDpDirectBound.lean), checklist 2.1.1; the other three are not on public main). The late chain is not
discharged.

**Security field.** The player-path exception reduces to one identical-until-bad coupling.
The counting step is proved (on the public branch `bramcohen/amine`, not yet on main) (`union_singletons`: at most q singleton guesses fixed before a
uniform `s` give mean ≤ q/|A|). Not proved: that the adversary view is independent of the
low half, that `secretAt sk m` is determined by it (`secretInj` is injectivity in the
message only), and the adaptivity premise. Note `Alt131.guard` proves c covers a 1/2^128
term but has **zero Lean consumers**, so that headroom is arithmetic, not wired up.

## Whole submission status · 16 December

**Mathematical forecast — 581.362853 μG remaining (16 December, at the 2,753 point; not updated for the 2,752 target).** (checklist: no room figure of this kind; its risk table puts room at 1,253.11 − d μG (A3) and its truth estimate at about 400 μG against about 22,500 budgeted, docs/CHECKLIST.md "Risk first" and 2.1.9) The [12 charges](#current-mathematical-forecast) add up to 5,656.476875 μG out of 6,237.8397285. Larger remaining amounts are better. The [paper argument](archive/Uniform2754ChainAssembly.md) joins the screened program, load calculation and public budget. A forecast uses calculated prices. Only Lean results for the exact inputs can certify them.

**Lean progress** — Current workbook shows 2 of 12 complete prices (checklist: all six price totals open, docs/CHECKLIST.md 2.1) and the latest checked warm load prices. Each verified price replaces its estimate once. Module timings and peak memory cover 4888 new modules. [factoredFit](../src/Uniform2754ChainPhysicalInvoiceFactored.lean) consumes five lower-load inequalities and one higher-load inequality.

| Stage | On paper or checked already | Still required |
|---|---|---|
| Ordinary local transitions | Lean checks for 392 shapes and 567 price pages | Reuse the checked pages with the final archive |
| Combine prices | Lean allPagesFit with explicit premises | Supply both actual bills to Screened |
| High loads D1 | [129 active rows](archive/Uniform2754ChainDirectFixGap.md), [overflow](archive/Uniform2754ChainMixedFixTerminal.md), late and complete cases priced | Physical prefix and endpoint lemmas, directed arithmetic certificates |
| Lower loads D2 outside the retained words | [Physical partition](archive/Uniform2754ChainMixedFixCoverage.md) and prices at all loads | Replace Lag.Valid, certify ordinary, exceptional, incomplete and late tables |
| Lower loads D2 retained words | [Warm](archive/Uniform2754ChainMixedFixWarm.md), [terminal](archive/Uniform2754ChainDueTransfer.md), [radius](archive/Uniform2754ChainRadius.md) audited | Formalize the cohort refinements, support and numerical inequalities |
| Execution E1–E5 | [Joint expectation](archive/Uniform2754ChainNonmixedFixJoin.md), [release](archive/Uniform2754ChainRelease.md) and [descent](archive/Uniform2754ChainNonmixedFixDescent.md) on paper | Implement the stateful reader, swap, marks, fixed-list meter and agreement proofs |
| All budgets E6 | [Assembly](archive/Uniform2754ChainAssembly.md) with one reserved tick | Instantiate underAverage with the same program and all previous proofs |
| Ideal program F1–F4 | Isolated precise retry proof and prior writer proofs. [Screened retry](archive/Uniform2754ChainOpening.md) on paper | Port precise stop and duplicate screen across all callers. Recheck correctness, flags and work |
| Images F5 and certificate G1–G8 | [Ideal program estimates](archive/Uniform2754ChainNonmixedFixProgram.md) | Implement three images. Prove simulation, resource bounds and eight fields. Machine costs remain estimates |
| Packaging H1–H4 | Partial measurements | Reduce sources, check size, schedule two workers within memory, clean replay and submit |

The older dependency audit describes the earlier route. Use this table and the linked arguments for the current route (2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current). Lean coverage is uneven. Counts of checked rows do not measure overall completion.

## Combined forecast

### Current mathematical forecast

**Conditional mathematical forecast** (2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current). Positive room means the model fits. The calculations are still being checked against the actual construction. None is an end-to-end Lean result.

The [whole three-role calculation](archive/Uniform2754ChainWholeThree.md) covers all 2,025 cells. It keeps 375 prior direct prices, replaces 1,500 ordinary prices and proves 150 cells empty on paper. The new branch pays 1,870.230648 μG including 62.978091 μG old reserves, 2 μG for extra pruning and upward rounding of the 1,500 prices. This saves 124.424155 μG. Physical transfer and arithmetic certification are still required.

The [high-load late replay](archive/Uniform2754ChainRimPostLagHigh.md) uses 18.018 μG across 942 rows. Replacing the archived remainder costs +6.071 μG. The alternative 7.255 μG estimate is excluded pending its additional comparison.

The [physical interior invoice](archive/Uniform2754ChainMixedFixCoverage.md) uses actualSplit and outsideSigned directly. It removes the 14.910061 μG sensitivity for a superseded calculation. No ordered rebate is claimed.

The step 36 estimate adds 3.051477 μG after reserve and rounding. The fallback sweep adds another 2.452975 μG at threshold 100 across all 936 rows. Both remain estimates.

Load 3 now uses the [checked terminal price](../src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean) of 0.350957700 μG. The aggregate correction limit is a separate proof target.

Load 4 uses the [checked terminal price](../src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean) of 0.054626071 μG in place of the estimate.

Load 5 uses the [checked terminal price](../src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean) of 0.976935797 μG in place of the estimate.

**Warm update.** The verified prices for loads [3](../src/Uniform2754ChainWarmProofQ3.lean), [4](../src/Uniform2754ChainWarmProofFourPrice.lean), 5, [6](../src/Uniform2754ChainWarmProofSixPrice.lean), [7](../src/Uniform2754ChainWarmProofSevenPackedPrice.lean), 8, 9 total 6.334534243 μG. The cap-nine estimate supplies the other 19 loads, updated with grouped forecasts where available and otherwise where the factored model is available. The combined cost rounds up to 958.915 μG (checklist: booked 951.624, proved 958.920 on a branch, docs/CHECKLIST.md 2.1.2). The change from the workbook plan of 920.097 μG is +38.818 μG.

Reserve 0.003198624 μG in early complete for 129 × 26 prefix rounding ticks. Remove this reserve if confirmed already paid.

**Terminal update.** The five-contact replay supplies estimates at loads 6–28. The forecast reserves 117.578906 μG pending the load 6 and later proofs. The underlying replay has 114.847206 retained, 0.806031 [overflow](archive/Uniform2754ChainCompactWindowLedgerDueTail.md) and 0.000314 pruning. The separate 0.123 μG remains counted once. This costs +3.346580 μG. The [prior mixed-price issues](archive/Uniform2754ChainRimPostLagFiveAudit.md) are bypassed here.

**Current stop scenario** uses 1,011.985 μG for higher loads (checklist: `deep` booked 1,013.0, 1,011.37 on paper, docs/CHECKLIST.md 2.1.6) and 4,644.492 μG for lower loads, leaving **+581.363 μG** of the 6,237.840 μG pool. The [combined ledger](../src/Uniform2754ChainDetailedLedger.lean) also requires the higher charge to fit 2,732.583 μG. Its separate margin is 1,720.598 μG. Both conditions fit numerically.

| Load | Current charge | Projected cost, μG |
|---|---|---:|
| D1 | Early complete and last endpoints | 499.097791 |
| D1 | Early gaps | 482.148838 |
| D1 | Late loads (see the D2 late row) | 18.018398 |
| D1 | Omissions, pruning and cushions | 12.719793 |
| D2 | Three roles | 1,870.230648 |
| D2 | Complete sizes from four | 376.549257 |
| D2 | Incomplete (482 is the quote for the 2,753 line; the batched target on `main` is 508.13: docs/SKELETON.md:685; checklist: 508.1, docs/CHECKLIST.md 2.1.5) | 482.000000 |
| D2 | Warm (checklist: booked 951.624, proved 958.920 on a branch, docs/CHECKLIST.md 2.1.2) | 958.915000 |
| D2 | Terminal including overflow and pruning | 117.578906 |
| D2 | Retained fixed (warm + terminal + this = 1,076.617; checklist: `retained` booked 1,069.3, docs/CHECKLIST.md 2.1.2) | 0.123000 |
| D2 | Late (checklist: `late` 1,144, docs/CHECKLIST.md 2.1.1; how this row, layer zero and D1 late map onto it is not established) | 829.896244 |
| D2 | Layer zero | 9.199000 |
| | **Total** (checklist: six totals, 5,981.1 together, no sum printed, docs/CHECKLIST.md 2.1.1 to 2.1.6; partitions not mapped) | **5,656.476875** |
| | **Remaining** (checklist: no such figure; see the note at the top of this file) | **+581.362853** |

The [direct late replay](archive/Uniform2754ChainRimPostLagLate.md) replaces 910.307 μG once with 829.896 μG across all 936 rows. It retains 9.199 μG for layer zero. This adds +80.411 μG to each scenario below. Charging the full late continuation instead costs 1,009.976 μG and leaves +401.283 μG in the first scenario. All figures are conditional on the numerical and physical comparisons.

| Early scenario | Ordinary, μG | Complete, μG | Incomplete, μG | Room with late stop, μG | Room with full late cost, μG |
|---|---:|---:|---:|---:|---:|
| Pair · All direct | 1,870.231 | 580.337 | 482 | +342.977 | +162.897 |
| Pair · Higher incomplete allowance | 1,870.231 | 580.337 | 526 | +298.977 | +118.897 |
| Pair · Earlier ordered limit of eight | 1,870.231 | 700.729 | 482 | +222.585 | +42.505 |
| Pair · Individual prefix ceilings | 1,870.231 | 580.337 | 354 | +470.977 | +290.897 |
| Stop · All direct | 1,870.231 | 376.549 | 482 | +581.363 | +401.283 |
| Stop · Higher incomplete allowance | 1,870.231 | 376.549 | 526 | +537.363 | +357.283 |
| Stop · Earlier ordered limit of eight | 1,870.231 | 543.204 | 482 | +414.708 | +234.628 |
| Stop · Individual prefix ceilings | 1,870.231 | 376.549 | 354 | +709.363 | +529.283 |

Each row is an alternative. Positive margins depend on the [carrier argument](archive/Uniform2754ChainRepairPhysicalCarrier.md), the incomplete suffix, physical transfer and numerical certification. The alternative incomplete allowances cover different prefix estimates and do not bound all remaining risk.

#### Previous comparison using the older ordinary estimate

All rows pay 2,154.278 μG for [ordinary cases](archive/Uniform2754ChainCompactWindowLedgerSimpleB.md), including both reserves and no signed deductions. They replace the old provisional residual in full. The incomplete cases receive 423 μG, rounding up the older estimate times 1.5 and the endpoint correction. The [complete cases](archive/Uniform2754ChainResidualSummary.md) include 0.040 μG for dropped terms. Lower costs and higher room are better.

| Carrier treatment | Available for residuals, μG | Complete cost, μG | Incomplete reserve, μG | Room left, μG |
|---|---:|---:|---:|---:|
| Plain, early ordered through 8 | 780.527 | 1,048.335 | 423.000 | -690.807 |
| Plain, early ordered through 10 | 780.527 | 956.191 | 423.000 | -598.663 |
| One direction paired, early ordered through 8 | 1,074.192 | 700.729 | 423.000 | -49.537 |
| One direction paired, early ordered through 10 | 1,074.192 | 580.337 | 423.000 | +70.855 |
| Stop at first departure, early ordered through 8 | 1,108.790 | 543.204 | 423.000 | +142.586 |
| Stop at first departure, early ordered through 10 | 1,108.790 | 376.549 | 423.000 | +309.241 |

Each row is a separate scenario. The [carrier arguments](archive/Uniform2754ChainRepairPhysicalCarrier.md) require that the later target directions remain free in the enlarged calculation. The incomplete reserve depends on transferring the archived suffix comparison. The ordinary mixed term still uses a forecast. No further savings on three-marker cases have been counted.

#### Earlier comparison including a provisional residual

**Partial forecast only.** Positive values are room left for the remaining work. The unresolved charge is the combined cost across loads 4–28 of later interactions with the selected markers, above the provisional residual already included. Neither column asserts that the remaining charges will fit.

The late trial replaces only columns 27–36 and late extra in the high-load ledger. Including [reserves](../data/Uniform2754ChainRepairPhysicalEndDebit.csv), it costs 17.630 instead of 683.376 μG. The other rows, gap charges and existing late stress reserve are unchanged. The right column includes the resulting 665.747 μG saving once.

| Ordinary scenario | Ordinary cost, μG | Room before late change, μG | Room with late change, μG |
|---|---:|---:|---:|
| No deductions | 2,152.440 | -176.988 | +488.758 |
| Primary deductions | 1,901.445 | +74.007 | +739.753 |
| Including secondary deductions | 1,700.513 | +274.939 | +940.685 |

The [ordinary calculation](archive/Uniform2754ChainCompactWindowLedgerForecastA.md) includes 125.905 μG estimated mixed increase using four loads. Its sensitivity range is 100.490–148.237 μG. These projections replace the ordinary charge in the common suffix comparison below. They are independent of the additional marker costs still under review. The early calculation uses the largest-excess version. The provisional residual is 293.607 μG.

### Previous comparisons

**Under mathematical review.** See the [current forecast](#current-mathematical-forecast) for the newest calculation. The [joint stress test](#joint-stress-test-before-revised-credits) removes inherited credits and varies the early argument. The historical projection below assumes the selected credits remain available.

**Reference projection is 501.318 μG.** Positive room means the projected charges fit. This uses the smaller schedule, the 14 selected groups and all 25 rounded load targets. The end-to-end proof is open.

Using 16-bit endpoint caps would spend 3.638671 μG of that room, leaving **497.679 μG**. This includes all 129 rows and assumes no savings from the ordered history trial.

The [pool inequality](../src/Uniform2754ChainRimPostLagLoad.lean) allows 3,523.587584 μG for D1 and retained charges together if the load targets and the late edge hold. That is their combined spending limit. The projected room above is what remains after estimated spending.

The ordered history trial could add 456.071 μG, bringing projected room to 957.389 μG. Neither forecast includes the optional late saving or the additional load 28 tariff trial. [Compare grids](#finer-grid-trial).

### Mathematical risk and break-even cost

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* The figures below describe the compact schedule only. They are conditional estimates. No allowance has been made for unresolved changes to the window prices. The history calculation already requires ordered continuation. Only the improvement from a different ordering calculation is optional.

| Cost included once | Estimated μG | Remaining mathematical check |
|---|---:|---|
| Complete histories through depth 26 | 813.937123 | Needs a justified prefix and ordered continuation, including repeated owners. |
| Grouped depths 27–44 | 695.323408 | Endpoint lifting is on paper. The contributing event bounds still need checking. |
| Partial covers with compact caps | 482.148838 | Integer replay matches. Connect geometric inputs to all 129 rows. |
| Pruning and corrections | 0.054809 | Check omitted mass against the actual retained histories. |
| Direct term | 920.089083 | Verify the joint removal and return assumptions on the same histories. |
| Terminal term | 114.232326 | Match the split to the same population as the direct term. |
| Truncation | 0.123000 | Confirm the cutoff with the final prices. |
| Loads 4–28 | 1,794.746021 | Replace once after combining the corrected middle, late and residual terms. |
| Late edge and fixed remainder | 919.506123 | Uses the existing late edge with no optional saving. |
| Total charges | 5,740.160732 | Budget 6,237.839728 μG |
| **Room before unresolved changes** | **497.678996** | Positive is favorable. |

The complete early and grouped late terms can cost **2,006.940 μG combined** if all other estimates hold. Each extra μG spent elsewhere lowers that ceiling by one. The alternative early calculation costs 357.866 μG versus 813.937 μG here. It replaces the whole early row.

| Extra cost elsewhere, μG | Maximum early cost at current late price, μG | Room with current early price, μG | Room with alternative early price, μG |
|---:|---:|---:|---:|
| 0 | 1,311.616 | 497.679 | 953.750 |
| 100 | 1,211.616 | 397.679 | 853.750 |
| 250 | 1,061.616 | 247.679 | 703.750 |
| 500 | 811.616 | -2.321 | 453.750 |
| 750 | 561.616 | -252.321 | 203.750 |

These are sensitivity tests. They assign no probability to a cost overrun. An unsupported cost is an open obligation even when the arithmetic fits.

### Joint stress test before revised credits

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* The selected ordinary cost of 1,521.687 μG already deducts about 452.998 μG from the earlier gross cost. The stress test removes that entire line and the old 273.059 μG residual. It inserts the revised gross ordinary of 1,958.003 μG and revised residual of 413.695 μG once each. It also charges 5.175 μG for omitted early rows and [6.942 μG for the late cap](archive/Uniform2754ChainLateReview.md).

| Early calculation | Early cost, μG | Room with no revised credits, μG | With extra post allowance, μG |
|---|---:|---:|---:|
| Reference | 813.937 | -91.390 | -106.300 |
| Merged ordering | 357.866 | +364.681 | +349.771 |
| Padded with full direction cost | 646.539 | +76.008 | +61.098 |
| Padded, also dropping auxiliary witness | 850.514 | -127.967 | -142.877 |
| Same, ordered through size eight only | 869.717 | -147.170 | -162.080 |
| Padded with reflection, no auxiliary witness | 538.707 | +183.839 | +168.929 |

The last column adds 14.910 μG from a separate post estimate as a sensitivity only. It may overlap the new residual. These are conditional scenarios. Remaining mixed surcharges lower the result one for one, and justified new credits raise it one for one. The main open issues are a positive prefix comparison, terminal conditioning, and the joint pricing of histories with middle events.

### Matched ordinary deductions

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* A separate 25-load replay preserves the old prices outside the prior-only branch so its gross is **1,976.827 μG**. Replacing the gross and deductions together avoids applying credits to incompatible prices. The table keeps the same 413.695 μG residual and the extra 14.910 μG sensitivity from above.

| Ordinary comparison | Cost, μG | Room with padded full direction, μG | Room with ordering through eight, μG |
|---|---:|---:|---:|
| Gross before deductions | 1,976.827 | +42.274 | -180.903 |
| After prior-only credit | 1,935.347 | +83.755 | -139.423 |
| Also active cases | 1,851.801 | +167.300 | -55.878 |
| Also single cases | 1,734.678 | +284.423 | +61.245 |

Positive room here is the amount available for **all** unresolved changes together, including the mixed surcharge. Each deduction is conditional on the [accounting hypotheses](archive/Uniform2754ChainCompactWindowLedgerAccounting.md). No other inherited deduction is used. The two columns differ in early history assumptions, and neither is a proved margin.

### Simpler route under review

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* This comparison replaces three entire charges in the compact forecast. The [simpler early calculation](archive/Uniform2754ChainRepairPhysicalPrefix.md) costs 850.126 μG with ordered terms through size eight and load 53. It grants the remaining partial word, pads the population and pays the full direction cost. It needs no inner-quarter or reflection argument. This test also reserves 3.897556 μG for [overflow and omitted prefix mass](archive/Uniform2754ChainRepairPhysicalPositive.md), 6.942 μG for the late cap and 14.910 μG of post sensitivity.

The new residual includes the reverse waiver, preferred departures and [summed slot premiums](archive/Uniform2754ChainInsertionReview.md). It costs 298.343 μG with the coupled target average or 731.182 μG with a maximum over target prefixes. Each includes mixed residuals once.

| Ordinary deductions allowed | Ordinary μG | Room using target average, μG | Room using target maximum, μG |
|---|---:|---:|---:|
| None | 1,976.827 | -44.683 | -477.522 |
| Prior only | 1,935.347 | -3.203 | -436.042 |
| Prior and active | 1,851.801 | +80.343 | -352.496 |
| Prior, active and single | 1,734.678 | +197.466 | -235.374 |

The last two columns are alternatives. The room shown must still absorb the mixed surcharge and any further repair exposures. The [earlier-pair analysis](archive/Uniform2754ChainPrefixReview.md) covers positive witnesses before terminal conditioning. The [terminal calculation](archive/Uniform2754ChainTerminalReview.md) prices endpoint increments given coefficient bounds. The missing step is a single physical argument connecting these estimates, including first use after the [right endpoint split](archive/Uniform2754ChainRightReview.md). The split is included. The maximum is a stress test. The average uses the exterior uniform ticket law and needs pointwise bounds before averaging. Do not add these changes to the earlier sensitivity rows.

### Common suffix scenarios

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* **Partial forecast.** These figures precede the [later repair costs](archive/Uniform2754ChainPostEnvelope.md) and the outstanding mixed corrections. The fixed-position trial alone exceeds the entire margin at load 20. The grouped method is under review. No end-to-end surplus has been established.

Each row uses the same [summed-slot residual with the convexity bound](archive/Uniform2754ChainRimPostLagContact.md) of 293.607 μG including the provisional mixed charge. The [common suffix with the existing terminal formula](Uniform2754ChainRepairPhysicalBulkTable.md) replaces the full early price including 3.924 μG for omissions and overflow. All other charges match the simpler route. Positive room must still pay for any increases in mixed or later repairs. The rightmost column includes only the three primary deductions.

| Marked roles | Early cost incl. exceptions, μG | Room without deductions, μG | Room with deductions, μG |
|---|---:|---:|---:|
| Largest excess | 815.451 | -1.375 | +240.773 |
| Three bins | 864.807 | -50.731 | +191.418 |
| First free | 888.666 | -74.590 | +167.558 |
| Two bins | 981.611 | -167.535 | +74.614 |

### Baselines before load adjustments

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* The 85-choice baseline leaves 519.445054 μG before the load adjustments. The table below reconciles that baseline with the selected calculation.

The [smaller calculation](archive/Uniform2754ChainRepairFold.md) leaves **330.259266 μG** if used instead. It spends 189.185788 μG to reduce the estimated number of recurrence updates by about 20× versus the prior rounded grid. Lean checks the recurrence rule and sum of 129 inputs. Pricing the individual inputs and meeting the resource limits are open for both alternatives.

The [ordered history trial](archive/Uniform2754ChainRepairPhysicalAudit.md) would add **456.071177 μG** to the smaller plan by lowering the early complete charge. The partial, endpoint and pruning amounts stay fixed. Lean now checks the reverse selection rule and the rolling count changes. The trial still needs a bound on the total weight of the selected histories and their opening prices. It is excluded from the forecasts above.

| Component | Cost in raw μG | Room remaining |
|---|---:|---:|
| Starting budget | | 6,237.839728 |
| History with 85 long menu choices | 1,798.639720 | 4,439.200009 |
| Direct with joint refinement | 920.089083 | 3,519.110926 |
| Terminal split | 114.232326 | 3,404.878600 |
| Truncation estimate | 0.123000 | 3,404.755600 |
| Outside with earlier histories | 2,885.310546 | 519.445054 |
| **Current total** (of this baseline, before load adjustments; not the current forecast) | **5,718.394675** | **519.445054** |

The restored history replay adds 0.187547 μG to the all-lengths cost. The narrower windows reduce that revised cost by 115.226217 μG. This takes room from 349.984929 to 465.211146 μG. The 85-choice replay gains another 54.233908 μG net. It spends 0.275280 μG on 70 rows and saves 54.509188 μG on the others. The conditional late saving of 80.940255 μG would raise room to 600.385308 μG. The partial later-return pilot is excluded from both figures.

Two allowance checks span all 25 loads. Requiring an actual miss saves an estimated 54.005184 to 58.105210 μG on terms with no middle or later charge and 32.364950 to 34.464692 μG on terms with exactly one charge. Applying only the lower estimates would leave 416.629400 μG on the smaller schedule. Both are conditional and excluded from the headline forecasts.

### Later-return pilot

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* Positive change consumes room. Negative change restores it. Each column compares with the same earlier estimate, so the columns must never be added together. These rows remain separate from the overall forecast.

| Load | Original cost | Stress alone | After later cases | After both and the age-10 correction |
|---:|---:|---:|---:|---:|
| 4 | 0.001 | -0.000 | -0.000 | -0.000 |
| 5 | 0.028 | -0.001 | -0.004 | -0.004 |
| 6 | 0.168 | -0.007 | -0.024 | -0.024 |
| 7 | 0.689 | -0.017 | -0.093 | -0.095 |
| 8 | 2.234 | -0.024 | -0.284 | -0.294 |
| 9 | 5.991 | +0.022 | -0.711 | -0.749 |
| 10 | 13.644 | +0.275 | -1.483 | -1.610 |
| 11 | 26.948 | +0.993 | -2.636 | -2.984 |
| 12 | 46.914 | +2.543 | -4.026 | -4.834 |
| 13 | 72.864 | +5.245 | -5.305 | -6.932 |
| 14 | 102.276 | +9.179 | -6.020 | -8.896 |
| 15 | 139.376 | +14.726 | -6.078 | -10.965 |
| 16 | 167.267 | +20.932 | -4.565 | -11.668 |
| 17 | 183.542 | +26.951 | -1.638 | -10.853 |
| 18 | 187.552 | +31.257 | +1.858 | -9.186 |
| 19 | 179.871 | +34.119 | +5.709 | -6.563 |
| 20 | 163.827 | +34.937 | +9.215 | -3.694 |
| 21 | 154.780 | +35.887 | +12.310 | -1.628 |
| 22 | 131.687 | +33.622 | +14.118 | +0.994 |
| 23 | 107.239 | +30.637 | +15.111 | +3.562 |
| 24 | 84.465 | +29.600 | +17.201 | +7.529 |
| 25 | 68.297 | +28.846 | +18.836 | +10.642 |
| 26 | 50.717 | +29.365 | +21.292 | +15.130 |
| 27 | 38.123 | +31.105 | +24.538 | +19.858 |
| 28 | 37.305 | +89.711 | +78.731 | +74.730 |
| **Measured subtotal** | **1,965.804** | **+489.901** | **+186.051** | **+51.466** |

All 25 loads from 4 through 28 have later-return measurements. The combined table below includes the additional adjustments.

Applying only these measured changes to 519.445054 μG would leave 467.979375 μG with the 85-choice history plan or 278.793587 μG with the smaller plan.

The pilot charges the full cost for unsupported later terminal cases and keeps the previous middle prices above the tested cutoff. No savings for pairs or mixed histories are included. The final column includes the age-10 correction for single later misses. Totals across all loads require further work.

### Combined measurements on completed loads

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* The combined calculation covers 25 loads. This replaces the preceding pilot for those loads and already includes their share of the prefix estimate. Missing measurements retain their previous prices.

Load 28 has the largest overrun at 69.706 μG above its reference. That loss is already included below. Only measured mixed cases receive savings.

| Change | Room gained in μG |
|---|---:|
| Later returns including age 10 | -51.466 |
| Mixed cases on 25 loads | +33.628 |
| Prefix with no middle or later charge | +54.005 |
| Single middle or later charge on 25 loads | +32.365 |
| **Net change** | **+68.532** |

Applying this subtotal alone would leave **398.791 μG** with the smaller plan or **587.977 μG** with the 85-choice plan. Both estimates remain conditional. The [calculation notes](archive/Uniform2754ChainRimPostLag.md) explain the disjoint terms.

If the ordered history trial is justified as well, the smaller plan would have 854.862 μG remaining. This includes the 456.071 μG improvement exactly once. It excludes the optional late saving.

### Finer grid trial

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* Each row uses the smaller schedule. Positive room is favorable. The rightmost column also assumes the ordered history argument succeeds. These are alternative forecasts.

| Grid | States | Room in μG | With ordered histories |
|---|---:|---:|---:|
| Original | 293,076 | 398.791 | 854.862 |
| Selected early groups | 398,125 | 501.318 | 957.389 |
| All groups | 882,717 | 523.356 | 979.428 |

The selected alternative switches 14 early groups to stride 8. It recovers 102.526 μG relative to the original grid. Lean checks the grid rule and the individual price certificates. Applying the prices to all physical histories remains open.


### Earlier calculations and assumptions

### Earlier baseline for comparison

This earlier baseline excludes the revised direct, terminal, outside and history calculations above. It includes the optional late saving.

| Component | Cost in raw μG | Room after cost |
|---|---:|---:|
| D1 including the alias correction | 2,185.931551 | 4,051.908178 |
| Direct with compact tables | 1,084.376004 | 2,967.532173 |
| Earlier and terminal cases, first two groups | 86.656492 | 2,880.875681 |
| Higher counts and wider terminal diagnostic | 2.592355 | 2,878.283326 |
| Retain both marks and correct return timing | 42.133090 | 2,836.150237 |
| Truncation estimate | 0.123000 | 2,836.027237 |
| Outside before corrections | 2,849.058514 | -13.031277 |
| Repeated charges | 39.717883 | -52.749161 |
| Adjacent endpoint | 61.613356 | -114.362517 |
| Terminal marker at 45 and eight labels | 0.185289 | -114.547805 |
| Late group saving, conditional | -80.940255 | -33.607551 |
| **Total** | **6,271.447279** | **-33.607551** |

Without the conditional late saving, room is -114.547805 raw μG. The separate projected cut 40 saving of 64.94197655 would move the total to 31.334426 if confirmed. It is excluded from the total.

The forecast uses a six-arrival cutoff, a screening threshold and proxy prices for the last two words. It includes all positive counts within that cutoff. Terminal price verification and the residual outside the cutoff remain open. The remaining room cannot yet be claimed as a proved margin.

### Alternatives under mathematical review

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* Room in raw μG, higher is better. Each row replaces the entire direct term. The right column adds the cut 40 projection once. No late group saving is assumed in the first two columns of figures.

| Direct calculation | Direct cost | Room excluding late saving | With late saving | With late saving and cut 40 |
|---|---:|---:|---:|---:|
| Earlier baseline | 1,084.376004 | -114.547805 | -33.607551 | 31.334426 |
| Sharper return delay | 928.522173 | 41.306026 | 122.246280 | 187.188257 |
| Sharper delay and remove consumed labels | 920.089083 | 49.739116 | 130.679370 | 195.621347 |

The 26-load comparison keeps the original rate for the last release and fallback cases. The sharper delay and the removal of consumed labels overlap. Their joint price is measured directly. The table leaves the separate duty calculation unchanged.

The independent terminal split reduces the duty estimate from 131.381937 to 114.232326 across 26 loads. Adding its 17.149611 saving to the last row projects 66.888727 raw μG without the late or cut 40 savings. The local identity passed in [Lean](../src/Uniform2754SmallDueSplit.lean). The state transitions, cutoff residuals and total still need verification.

### How much additional cost could the calculation absorb?

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* Each row assumes the joint direct refinement and the separate terminal split. The middle column holds back the late and cut 40 savings. Positive room is the total allowance for all unresolved costs together.

| Outside calculation | Room before late and cut 40 | Room including both |
|---|---:|---:|
| Earlier outside estimate | 66.888727 | 212.770958 |
| New nine-step estimate before correcting surrounding histories | 141.271246 | 287.153477 |
| With earlier histories across all 25 loads | 132.153223 | 278.035454 |

The 25-load comparison projects an additional 74.382519 raw μG. It already includes the first-choice improvement. The earlier histories use 9.118023 of that gain, leaving 65.264496 over the earlier outside estimate. The last row retains the old assumptions about later returns. No row is certified.

### Replaying the strict earlier-gap rule

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* The proved split allows ties on the later side only. These runs replace the entire D1 estimate, including cut 40. Each line also includes the joint direct estimate, terminal split and earlier histories. Unresolved later returns still have to fit in the room shown.

| D1 replay | D1 cost | Room without late saving | Room with late saving |
|---|---:|---:|---:|
| Matched histories | 2,120.049054 | 198.035720 | 278.975974 |
| Strict earlier gaps on short rows | 2,116.201930 | 201.882844 | 282.823098 |
| Also on middle rows | 2,047.186485 | 270.898288 | 351.838543 |
| All lengths | 1,967.912298 | 350.172475 | 431.112730 |

Each replay sums 129 width and load rows. The integer conversion follows Uniform2754HighSourceOrbitFirstSimple.py. The row prices themselves are numerical projections.

## Integrated checks on the current path (2,753 fallback line; newest entry 16 December)

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current) Module and theorem names in this log refer to the private tree unless a link to `src/` is given; most are not on public main and are not listed in `tables/EXCLUDED.csv`.* **16 December · 16:39 PST** Workbook shows 581.362853 μG forecast with 2 of 12 prices checked (checklist: all six price totals open, docs/CHECKLIST.md 2.1). [Remaining proof bodies](archive/Uniform2753DraftStatus.md) · Contribute



**16 December · 16:30 PST** Workbook shows 581.362853 μG forecast with 2 of 12 prices checked. [Remaining proof bodies](archive/Uniform2753DraftStatus.md) · Contribute



**16 December · 16:17 PST** Workbook reserves 3,354 prefix rounding ticks, leaving 581.362853 μG conditional room. [Remaining proof bodies](archive/Uniform2753DraftStatus.md) · Contribute



**16 December · 15:55 PST** Workbook reserves the full terminal allowance. Conditional forecast 581.366052 μG. [Lean draft checklist](archive/Uniform2753DraftStatus.md). New contributors.



**16 December · 15:35 PST** Overview has 4,745 checked modules. [Remaining proof bodies](archive/Uniform2753DraftStatus.md) are now tracked separately from replay. No new price booked.



**16 December · 15:26 PST** Workbook rows 545–573 show 16/22 lookups, 4/22 width comparisons, and 2/22 row bounds conditional on actual prefix inputs. The 28 side bounds passed individually and together. The split wire proof passed at 7.05 GiB maximum. The distinct-input lemma still needs a bound on the exceptional event. Load 11 projection evaluation is under repair. 4,727 files passed the audit.



**16 December · 14:57 PST** Workbook rows 545–573 now distinguish table lookups (10/22), width comparisons (2/22) and conditional row bounds (0/22). Lean passed the addition rule and rounded totals. Per-load inputs and final integration remain open. 4,691 files passed the source audit.



**16 December · 14:46 PST** Workbook refreshed for 4,666 verified files. Lean checked the width aggregation identities, fresh message averaging and lookups through load 12. The combined wire proof hit the memory guard and is being split. The 583.29 μG forecast still depends on unverified inputs.



**16 December · 14:38 PST** Workbook refreshed for 4,639 verified files. [Shared calculation](archive/Uniform2753FlatReuse.md) reproduced all 66 prices exactly in C++. Lean passed the load 7 samples and load 28 last-row test. Prefix checks and final assembly remain open. No additional credit.



**16 December · 14:19 PST** — Load 5 passed all 57 checks. Its verified 0.976935797 μG replaces the estimate. Workbook projects 583.291406 μG remaining. NativeNine17 checked all 5,931 non-fourth-date inputs. PhysicalCore passed. These are intermediate results.



**16 December · 14:08 PST** — [Shared calculation pilots](archive/Uniform2753BuildReuse.md). The six short pages and four mixed pages passed. The original load-10 consumer accepted the mixed batch. The remaining 99 batches are unverified. Keep the originals for now. Workbook projects 584.268322 μG remaining.



**16 December · 13:59 PST** — [Verification reuse](archive/Uniform2753BuildReuse.md). Six pages checked together in 23.48 CPU-seconds vs 81.31 separately. InstalledGame and WireRoutes passed. The five-target build simulation counts shared imports once. Workbook projects 584.268322 μG remaining.



**16 December · 13:43 PST** — [Format ownership and remaining premises](archive/Uniform2753WireOwnership.md). WireFlight.acceptedPair and CleanReward.cleanEq passed. The different-pair outcome remains explicit. Workbook projects 584.268322 μG remaining. Both primary inboxes checked.



**16 December · 13:34 PST** — Both directions of canonical packet encoding passed. Service confirmed NewPooled and NewFlight. The accepted route and the connection to the physical key still need checks. Workbook shows 584.268322 μG projected. No conditional savings credited.



**16 December · 13:28 PST** Workbook rows 527–543 now include 66/66 cases for all five alternatives. Sharing the actual block-5 checkpoint costs 93.022749 μG and leaves 77.782700 μG within the 170.805449 late allowance. No top-level credit. [Methods](archive/Uniform2753GridForecast.md). Lean accepted four indexed samples across all widths in 61.3 s at 8.451 GiB, 14 side groups, PositiveNine, the revised packet codec and Offered.authentic. Real table coverage, final game comparison and full resource measurements are outstanding. 4,515 checked modules, 14.814 GiB peak.



**16 December · 13:20 PST** Workbook rows 527–543 compare all 66 cells with common weights, 93.507672 μG used, 77.297776 μG room inside the 170.805449 late allowance. Separate checkpoint reuse test 55/66. Lean accepted the common checkpoint, shared inputs, conditional price bound, all four load-7 sample entries and 13 side groups. 4,499 checked modules, peak 14.814 GiB. Overall 584.268322 μG remains a forecast. Check both mailboxes with `python3 -B primary_inbox.py`.



**16 December · 13:09 PST** The workbook records q9 warm actual 0.929459554 μG, exactly on the current forecast. Lean checked packetWords, Valid.bindOrDifferent, the cross-width terminal identity, 11 side groups and the first three sparse table samples. NewWitness passed on the primary queue. Reduced padding numerical replay 60/66 at this snapshot, no partial savings included. 4,477 checked modules.



**16 December · 13:01 PST** Workbook rows 527–540 show 93.523843 μG used and 77.281606 μG internal room on the completed original-padding replay. The reduced padding run is 40/66 at this snapshot. Lean accepted eightInputs, eightCompact, nine side groups and Top.boundGates. Concrete prefix receipts and whole-game comparison remain open. [Replay notes](archive/Uniform2753GridForecast.md).

**2753 coordination** — Local service owns Costs, Runs, machine images and physical pack/unpack. Primary owns IdealSecure and transport for the opposite selected HT3 quotient with four complete siblings. Check both the private relay and the local Uniform2754ChainMailbox.py primary check in trade2755. Acknowledge each separately. The working layout is agreed. No final certificate yet. *(Ownership as of 16 December or earlier; current owners are in the CHECKLIST.md risk table, "Risk first".)*



**16 December · 12:42 PST** Workbook rows 527–532 now distinguish compressed integer replay from Lean receipts. 56 of 66 two-date cases and 15 of 66 joint cases in this snapshot. No partial total is counted as a saving. Lean accepted eightRow for the common eight-page layout and the first five side groups. The full price remains open. 4,433 checked modules, 14.811 GiB peak.



**16 December · 12:32 PST** `docketLimit`, `docketInputs` and the side multiplier passed. The numerical certificates remain open. CH16 geometry, CH17 moments and CH19 range composition passed on full imports. Workbook records the first of 28 local side checks at rows 482–514. Rows 516–525 compare the shared 8-date replay, estimated at 124.946 of 170.805449 μG before compression. No new price credited to the overall forecast. The peak of 14.81 GiB requires a low-memory partner.



**16 December · 12:10 PST** [Shared table results](archive/Uniform2753GridForecast.md) cover all 66 cells. Three terminal evaluations passed Lean including two at load 28. The grouped bound from a82841a0 passed against real imports for dates 32–39. Workbook rows 473–480 show estimates only. The scaled table uses 63.862036 of 170.805449 μG before prefix compression. No credit to the overall forecast. Load 5 is splitting a job that exceeded 15 GiB.



**16 December · 11:53 PST** Lean checked `transferLimit`, `inputsOpen`, `inputsProjection` and `profileDominates`. Both late terms now accept a common set of price bounds. The numerical certificates for those inputs and the outstanding direct rows remain open. The 60-cell replay matches archived moments at both dates and is diagnostic only. Workbook tracks 4,330 checked modules. Projected room remains 584.268322 μG.



**16 December · 11:37 PST** Workbook rows 402–467 now track 66 late prices individually. Load 7 at width 16 passed at 311,686 ticks. No slippage. SharedSeven and PaidSevenWith certify the same price. Projected room stays at 584.268322 μG. The residual limit inside the late price is 170.805449 μG.



**16 December · 11:26 PST** Workbook rows 386–394 separate the checked prefix lemmas from numerical input checks. Conditioning, packet bounds, weighted sums, UniversalPages and UniversalCharge pass. DirectLimit accepts per-cell inequalities without the census premise. Establishing those inequalities and the profile charges is still open. Projected room 584.268322 μG.



**16 December · 11:19 PST** All 29 degree checks and UniversalLate pass. The new workbook lists the proof modules for the prefix calculation in rows 386–391. The numerical rows have separate obligations. No change to the projected 584.268322 μG remaining.



**16 December · 11:10 PST** Workbook now uses 0.054626071 μG for load 4 after Lean verified the unique pending prefix calculation. This recovers 0.163878210 μG. The forecast has 584.268322 μG left. Load 5 still uses its estimate. The proof connecting individual packet bounds to the full prefix is in progress.



**16 December · 10:59 PST** `sharedGeometricLimit` passed. It reduces the open part to two sets of 29 weighted bounds plus the side costs. The combined opening estimate is 56.178971 μG under that simplification. CH17 and CH18 still need the link from the physical histories to numerical moments. Workbook rows 380–386 track the conditional proofs separately. The load 8 terminal join passed, and 27 of 29 shared late rows passed.



**16 December · 10:48 PST** censusMoment derives the general moment cover from profile bounds. singleEnvelope uses the same 29 columns for all 28 gaps at each date. Numerical bounds remain open in CH18. `pricedShared` also passed. Projected room is unchanged at 584.104 μG.



**16 December · 10:45 PST** All 20 remaining warm loads now have grouped forecasts. Retaining pair masks for loads 12–28 saves a modeled 2.011630 μG relative to the original estimates. Loads 9–11 cost 2.203887 μG more. Net new estimated charge 0.192258 μG. Workbook shows 584.104 μG projected room. The finite opening comparison, exact lookup pilot and width reuse passed. Numerical coefficients and final charges remain open.



**16 December · 10:38 PST** The load 4 terminal price passed at 0.218504281 μG. Load 7 terminal inputs are checked for all 12 dates and widths. `shareFive` passed in two modules under 7.6 GiB each. The workbook includes the first eight grouped estimates and shows 555.263 μG projected room. Additional grouped estimates are pending.



**16 December · 10:31 PST** The opening at load 7, width 16 and all five batches of scalar comparisons passed. Shared prices still require the remaining pages and residual proof. The split load 9 forecast is 0.929459554 μG, pending Lean. Workbook shows 584.448 μG projected room.



**16 December · 10:22 PST** Warm load 8 is checked at 0.380841687 μG. Projected room is 584.515948 μG. All 45 late coefficient cells, their assembly, the seven generated pages and the conditional opening price passed. The full load 7 price still needs the suffix and coefficient receipts. Width sharing is excluded from the forecast. Workbook



**16 December · 10:09 PST** All 66 candidate prices replayed. Sharing the last six steps lowers 44 prices and preserves 22. Workbook rows 375–378 show the conditional 20.864901 μG saving within the late pool. The original budget stays active. Lean verified six generated pages, the date connection and the equality of rounded terminal inputs. The load 7 price is still pending.



**16 December · 09:51 PST** The first opening table passed after including the excluded positions. Lean checked three successive generated pages and the three shared pricing lemmas. The workbook includes rows 348–369 with a separate entry for the load 7 price. Width sharing is a separate test and has no budget credit. The current forecast has 584.630 μG left.



**16 December · 09:37 PST** The shared seven-step audit passed. Lean regenerated and checked the first 2,569-row page. The opening coefficient generator needed a separate rule for excluded positions, and its checks remain pending. The layout encoder reproduced all 13,951,574 input keys in C++. Lean decoder verification is in progress. See workbook rows 348–364 for separate counts. Load 4 needs a light pairing at 13.77 GiB. Projected room remains 584.630 μG.



**16 December · 09:29 PST** The general opening price proof and all three date transitions passed with full imports. The load 7 example still needs its concrete inputs. The workbook tracks these steps in rows 348–357. The degree-eight job peaked at 13.08 GiB and should run with a lighter job. Projected room remains 584.630 μG.



**16 December · 09:16 PST** [Submission audit](archive/Uniform2753Reuse.md) shows 35.22 MiB for the selected new imports and 38.50 MiB for the wider set under aggressive shortening. Both exceed 32 MiB. No full replay yet. The load-7 stage-six arithmetic passed on all 2,569 rows at 12.50 GiB with proposed coefficients. Workbook rows 298–346 separate arithmetic, complete joins, memory and size. Approval of the arithmetic alone changes no price. *(Scope differs from checklist 4.1, about 528 MiB, and from the top theorem's closure, 114.91 MiB of excluded modules; not reconciled.)*



**16 December · 09:02 PST** The workbook tracks both sets of 66 conditional Lean fee checks, all passed. The 66 opening and later-stage joins remain open. Rows 329–332 show memory from successful checks. 146 modules exceed 11 GiB. Keep those within the limit and pair with lighter work. The largest passed at 13.005 GiB. Shared proofs are now matched to their full source family to avoid collisions.



**16 December · 08:49 PST** All 66 original prices match the replay. Under the alternative fourth-date bound the full cost increases by 3.090158 μG, leaving 149.940548 μG before residuals within the late allowance. Workbook rows 298–316 separate the two cases. All three opening tables for load 7 at width 16 passed. For an independent replay in the proof directory run `bash uniform2753_prices.sh /tmp/late-check --joint` or omit `--joint` for original prices. Requires GMP, C++17, xz and Python.



**16 December · 08:42 PST** Workbook rows 298–308 show overlapping checks for 66 remaining late prices. 60 match the original exact replay, 54 have Lean fee checks conditional on the opening input, and 0 have the complete join. The first 12 late prices are integrated. Projected room stays at 584.630 μG. The alternate fourth-date prices are under test and carry no booked savings.



**16 December · 08:17 PST** Invoice joins the pooled residual rule and retained-price rule. FourthPaid checks load six at width 16 without extra assumptions. Use the portable tables for the remaining 66 pairs. Workbook rows 276–296.



**16 December · 08:10 PST** [ThroughSix](../src/Uniform2753ThroughSix.lean) discharges the first 12 of 78 late prices. Bounds for the other 66 and their aggregate residuals remain open. The table transfer rule passed. Its numerical payload is separate. Workbook rows 276–288. *(Checklist 2.1.1, O4: the twelve totals are committed and the glue is unwritten; whether ThroughSix is that glue has not been determined.)*



**16 December · 08:03 PST** [2,753-byte proof](archive/Uniform2753Frozen.md) · All four layout checks and the conditional pooled theorem passed. The late section has 153.030705 μG for residuals if the proposed load-20 schedule passes. This is internal to the existing cap. Workbook rows 276–280.



**16 December · 07:52 PST** [Shared proof checks](archive/Uniform2753Reuse.md) · 64 checked modules for the 2,753-byte route including the four row families. The rounded price assumptions leave 584.629566 μG. The arithmetic passed. The price proofs and execution links remain open. See Current rows 215–264.



**16 December · 07:36 PST** [Reusable proof checks](archive/Uniform2753Reuse.md) · 57 checked modules for 2,753. The compact lower trees match the expanded sources and the integrated receipt theorem passed. Amine’s grouped calculation passed with real imports, including all 560 reads of a load-six instance. Current rows 215–247 track checks. Projected room 584.629948 μG.



**16 December · 07:07 PST** [HT3 and wire status](archive/Uniform2753Frozen.md) · 50 modules passed for the 2,753-byte profile including the ninth level, ordering, conditional setup, byte layouts and carried digits. Load three now costs 0.350957700 μG. Projected room is 584.629948 μG. Current rows 205–223.



**16 December · 06:55 PST** [Tree status](archive/Uniform2753Frozen.md) · Three reference schedules and the 411-join top scan verified. HT3 shortened cap raised to 14. The replay still leaves 977 signing calls, 233 key-generation calls and 962,528 bytes of list space. Actual placement, fees, comparison and remaining lower prices open. See Current 185–217.



**16 December · 06:33 PST** Network calculation · Lean checked pair selection and collision charges for 255 priced joins plus up to 768 modulus-one joins, given valid feeds and fresh reads. Current rows 185–191 track the next checks. No new aggregate prices.



**16 December · 06:16 PST** [2,753-byte Lean connection](archive/Uniform2753Frozen.md) · 23 modules checked. Four counts, 36 list certificates, both residue widths and seven failure laws now link conditionally. Physical sampling, placement, outstanding prices, final comparison and machine remain open. See Current rows 158–184.



**16 December · 05:46 PST** [Unchanged-FTS 2,753-byte profile](archive/Uniform2753Frozen.md) supersedes the changed last block. Model reserves 977 signing and 233 key-generation calls. Current rows 144–156 compare alternatives. Keep original lower proofs running. No forecast is credited as a Lean result.



**16 December · 05:26 PST** [2,753-byte comparison](archive/Leader2754.md) now fits the current list buffers at 120 / 72 / 90. Estimated 1,208 calls remain at original retry limits. See rows 144–156 of Current. Keep shared proof work on the baseline until the new guard, residues and cycles are priced.



**16 December · 05:13 PST** [2,753-byte target and 2,754 comparison](archive/Leader2754.md). Reusable proof work continues. QuickAudit and the reduced load 6 width 16 price pass. The baseline workbook shows 8 of 78 late prices and all 60 higher-load integer checks. The revised warm estimate uses the repeated fallback.



**16 December · 04:41 PST** Both recurrence samples and RollFour with full price pass. Middle6U16 and the accelerated opening from page 5 of Middle5U16 pass. Corrected shared scalar diagnostic 55.291663 μG remains unverified numerically. Service replay continues.



**16 December · 04:35 PST** Load 4 widths 16 and 32 pass. All eight middle transitions pass at load 5 width 16. The numerical side certificates and remaining prices are still open. Service replay is underway.



**16 December · 04:22 PST** Load 4 width 16 has passed the full replay. Both shared decks through load 6 pass. The first two middle transitions and opening at load 5 width 16 pass. The new scalar path calculation remains a scenario until enumeration and arithmetic pass. Service replay continues.



**16 December · 04:10 PST** Fixed-gap costs and the sum over names pass. The scenario records earlier pooling at loads 4–6. The primary forecast holds pending replay. Only load 3 has complete late charges. Service recovery continues.



**16 December · 04:00 PST** Shared terminal prices for loads 4 through 6 now pass. Only load 3 has all three full rows checked. Service replay is ongoing.



**16 December · 03:46 PST** The load-four through load-six terminal wrappers now pass conditional on the common table. The shared residual and 75 late rows remain open. The current terminal estimate includes the five-contact replay, overflow and pruning once. The signer revision is under replay.



**16 December · 03:28 PST** All three load-three widths are fully priced. The rounded table sums to 647060628 ticks before the shared residual. The remaining 75 rows still require proofs. The two-moment estimate leaves 576.900052 μG before further changes. Service replay is in progress.



**16 December · 03:21 PST** Widths 16 and 64 at load three are fully priced. The residual is zero through load six. The initial indexed transition passed at load six. The current screening forecast leaves 584.143052 μG before open items. Service image replay is pending.



**16 December · First complete numerical row.** Load 3 at width 64 passed at 1 tick against 13. The residual is zero through load 5. Other widths are in replay. Hold image-dependent results pending clean checks after the two implementation corrections. The image generators are ahead of the checked image until that replay. The terminal pooling trial and open-gap diagnostic have no booked credit.



**16 December · First twelve-date replay.** Width 64 at load 3 is at most one direct tick conditional on two coefficient tables. Middle table checked. Final table in progress. Incomplete dates remain separate. The other widths have started. No additional credit applied.



**16 December · Detailed terminal forecast** Workbook row 142 shows 848.459442 μG conditional room. The extra 49.371716 μG beyond mixed comes from applying the cutoff only on full steps. Lean checked the offer total and the first three width-64 recurrence steps at load 3. All six integer tests agree with the new terminal projection. The 78 comparisons and two residual bounds remain open.



**16 December · Load 7 booked** The warm prices through load 7 total 5.024233002 μG. The overall forecast includes 951.840 μG for warm (checklist: booked 951.624, proved 958.920 on a branch, docs/CHECKLIST.md 2.1.2) after replacing those estimates. The rounded proof premises leave 588.4397285 μG. Terminal cutoff improvements are excluded pending replay. The sparse backward step and first two root coefficient checks passed.



**16 December · Twelve dates combined** Lean checks the joint budget reduction and the smaller projection schedule. All 230,230 load-22 scalar prices passed. Numerical aggregation, other loads, sign and verify remain open. The 121 terminal comparisons suggest a 3.749099 μG gain that remains excluded. The partial source estimate is 1,045,786 bytes over the limit after projected reductions.



**16 December · Shared block calculations** Lean checked the common block tables and the rounding allowance for one combined step. 117 of 121 terminal comparisons have numerical results. The projected improvement of 3.747 μG remains excluded. The full comparison is still open.



**16 December · All four offsets integrated** with exact formulas in Sliced and Fused. The pooled target still needs 78 direct and residual comparisons. Terminal diagnostics 113/121. Source size is over budget even with the optional compact table in current projections.



**16 December · Four warm loads checked** including the tighter load 5 and the new load 6. The other 22 loads still use estimates. Verified all first-offset partial block coefficients. Terminal comparison 106/121. The 78 price comparisons remain open.



**16 December · Mixed schedule** checked the sum of 78 proposed caps and the reduction to individual price comparisons. All 78 comparisons are open. The conditional forecast is 799.303726 μG remaining. No savings booked. Terminal comparison 96/121.



**16 December · Direct bound checked** across all 12 dates. The 78 price comparisons remain open. Terminal diagnostics cover 93 of 121 groups and suggest 2.750580 μG of savings, excluded pending proof.



**16 December · Reduced recurrence and rate grids.** All 150 shared grid checks and the combined import passed. [Direct proof](../src/Uniform2754ChainPrefixProofFinalCost.lean) connects both invoice providers with the compressed recurrence. [Trial total](../src/Uniform2754ChainPrefixProofOffer.lean) checks 764887065 ticks and requires the 78 width and load inequalities. Potential savings of 100.443095 μG remain excluded. Actual coefficient tables, final numerical bounds and service account still open.



**16 December · Third warm price verified.** All 21 checks for load 5 passed. Its charge of 4.694885990 μG replaces the estimate. [Batched fit](../src/Uniform2754ChainPhysicalInvoiceBatched.lean) checks the revised conditional totals. [Terminal arithmetic](archive/Uniform2754ChainLateProof.md) reaches both integer tables. The workbook shows the 936-case comparison separately. No projected savings were applied.



**16 December · Shared terminal tables** Lean now permits reusing one interpolation grid for all smaller loads. The 28 packed price comparisons and all 40 load-5 endpoint values pass. Remaining work includes the final menu assembly, numerical coefficient checks and integration. Forecast unchanged.



**16 December · Partial replay** The integer recurrence is checked through the starting price. One coefficient table at active load 28 passed with 11.65 GiB peak RSS. All geometry heights passed and 4,916 constants match the originals. [Source sizing](archive/Uniform2754ChainFootprintMixed.md) is still conditional on naming and missing modules. No extra savings booked.



**15 December · Integer transitions** [Late ledger](archive/Uniform2754ChainLateProof.md) checks the aggregate target of 870,209,284 ticks conditional on all 936 comparisons. The full block price and packed activation identities passed. The cap of nine now passes through seven warm stages. Load 5 is next for a complete price. A compact geometry pilot passed height 8.



**15 December · Mixed prices** The 936-row sweep adds 2.452975 μG for the fallback and the warm cutoff adds 0.896 μG. Lean checks the revised budget implication and the partial block interpolation identity. Actual row bounds, end payments and full assembly are open.



**15 December · Physical prefix.** [Mixed.Phys.nativeCost](../src/Uniform2754ChainPrefixProofNative.lean) checks the route from physical packages to the initial price. The remaining inputs are the terminal payment, final partial block and numerical full-block rows. The direct C++ prefix emits 13.5 billion contributions. Work is underway to reduce that replay. The workbook includes the revised warm estimate. It excludes 2.457264 μG of provisional savings from 84 terminal groups.



**15 December · Block entry bounds.** Lean verifies each grouped coefficient and its use in Single.WordCheck. The mixed rule still needs its transition and the ordered stopped-path comparison. The workbook separates shared rate grids from completed prices. The comparison for 77 terminal groups suggests a gain of 1.772455 μG, excluded pending proof. The charge forecast remains 5,641.141702 μG.



**15 December · Block recurrence** [Bundle](../src/Uniform2754ChainLateProofBundle.lean) carries the profile and mask tests through successive blocks, including the end case. Pricing the combined states is open. Ordered estimates account for nearly all the late cost. Warm stage one and the full 28-load test row passed. The workbook includes 67 of 121 terminal comparison groups, totaling 1.175832 μG of uncredited estimated savings. The signer cache fix passed all 16 forced routes.



**15 December · Prefix rates** [rateExact](../src/Uniform2754ChainLateProofRecover.lean) verifies the local recurrence for each label. The 44-step interval sizing replay completed. The joint numerical sum is open. Warm stage one and a 3,712-entry high-load test passed. Terminal estimates for 56 of 121 groups are visible on Current, excluded from booked room. Six metered machine round trips passed in testing. The implementation proof is open.



**15 December · Grouped prices** [groupedCensus](../src/Uniform2754ChainLateProofLabelPrice.lean) gives a concrete upper bound by label frequencies. The mask counts, slot price, block discounts and profile agree exactly with their ungrouped definitions. Evaluating the sum remains open. The terminal replay reproduced 41 controls for loads 3–12. The new estimates are lower but still require verified weights. No margin change.



**15 December · Active companions** Lean now checks the late mask filter using only active companions, the ordered bound at steps 41–44, the terminal tariff identity and the seven-step warm trace comparison. Their numerical totals remain open. The current codec passed 1,024 trials. The complete implementation and its proof remain open.



**15 December · Grouped averages and warm simplification** Lean verified the upper bound using label frequencies. The remaining numerical specialization is open. All 26 workbook warm entries match the checked arithmetic in sweepBound, which still takes 24 price witnesses. The missing-pair estimate passed. The current pooledFit passed. Rechecks of dependent service modules are underway.



**15 December · Physical comparison** ServicePhysical covers every budget conditional on the shared physical premises and the numerical inputs. [Standing assignments](archive/Uniform2754ChainStanding.md) separate the two sessions. For fixed paths and stops, tableCell verifies a two-state transfer. localCell removes schedule enumeration with a separate upper bound. One load-28 warm profile passed all 435 entries. No new complete price.



**15 December · Rank and terminal reductions** pathCell bounds the projected part on actual draws by a path sum with rank products. Radius.tenDue and Radius.charges reduce the terminal price to 26 numerical rows. Both sums need evaluation. ServiceComplete passed. No new price. *(Checklist 2.1.2 names one open sum for the terminal: Σ over loads 3 to 28 of `rowCharge i` ≤ 117.578906.)*



**15 December · Warm load 4** All 16 files passed. The verified price is 0.037353309 μG. afterFour checks the combined replacement. Warm rounds up to 931.713 μG. The step 36 projection adds 3.051477 μG after reserve and rounding. This is estimated. The workbook leaves 611.021027 μG and the rounded conditional Lean targets leave 611.0197285 μG. *(Checklist 2.1.2: warm is booked at 951.624 μG on `main`; the only proof closes at 958.920, on a branch.)*



**15 December · Late and terminal checks** menuCell feeds the compressed run bound into every late cell. The cost of the menu remains open. Terminal panel3 covers all admissible inputs at load 3. The screened sign bound passed. Warm load 4 still needs the remaining rear checks and assembly. No new complete price.



**15 December · Schedule coverage** Lean verified the canonical stopping rule and coverPlan. Numerical schedule prices remain open. No margin change. The 408 checked modules include 54 service modules. Peak RSS was 10.876 GiB.



**15 December · Exact history weights** Lean verifies the exact weight of a recorded region and regroups overlapping records by stopping vector. A missed earlier test gives zero contribution. The per-group numerical upper is still open. The incremental warm invoice can now replace estimates one checked load at a time. The complete load-4 check is pending.



**15 December · Finite history cover** The census bound now starts from the actual event, selects witnesses, freezes prefixes, proves replay and counts distinct recorded events. Remaining work includes bounding their total weight and the ordered and incomplete terms. Screen.seven is checked, with service comparison pending. No new complete invoice.



**15 December · Writer and witness selection** The first service checkpoint covers the screened writer, call cost and partial simulation. Service comparison remains open. The late proof selects earlier witnesses from First and verifies the unique last exception. The full weight calculation is pending. No new complete price.



**15 December · Block prices** The snapshots theorem now accounts for the prepaid factors once per owner and groups the remaining rates using the last three blocks and current offset. Still needed are the actual prefix cover and total weight by group. Warm load 4 has a checked fourth-stage example with supplied weights. No new complete price.



**15 December · Dated prefix prices** Lean verifies the grouped recurrence and its use under explicit history and mass hypotheses. The tighter age rule and fallback both passed. The terminal pilot covers every entrant count for one mask, and the load-4 warm test covers one output group. Neither closes an invoice. Forecast room remains 614.110504 μG.



**15 December · 229 checked modules.** [Warm load 3](../src/Uniform2754ChainWarmProofQ3.lean) passed all 64 checks. The checked price of 0.000147525 μG gives +0.000145049 μG slippage. Together with 25 estimated loads, the warm charge is 931.674851055 μG before rounding to 931.675 μG. The first-failure exposure, final-position factor and unconditional fallback passed. The fallback needs tighter moments in the main range. *(Checklist 2.1.2: warm is booked at 951.624 μG; 931.674851055 is `groupedTotal`, arithmetic only, docs/TOP_OF_CHAIN.md section 11.)*



**15 December · 156 checked modules.** [Late geometry](archive/Uniform2754ChainLateProof.md) includes all heights, the final factor and the reduction to prefix moments. Physical scalar proves the two-word bound through load 77. Terminal endpoint awaits numerical receipts. These do not certify another full workbook price. Peak successful RSS 10.54 GiB.



**15 December · 78 checked modules.** The pooled warm policy adds 11.578 μG of estimated slippage, leaving 614.110504 μG. Lean checks the budget implication and the counting recurrence for late templates. Heights two through nine are verified. Numerical component bounds remain open.



**15 December · 53 checked modules.** All 936 late targets sum exactly. The physical split and support proof remove 489 projected and 780 incomplete terms. Numerical comparisons still needed. The terminal rank reduction and the two-word kernel are checked, with the physical comparison still required. Warm ranks checked through load three.



**15 December · 36 modules checked.** The full budget range follows from the listed price and service hypotheses. The reverse exchange preserves the preparatory view and separates mark costs from the reference bill under a pathwise inequality. Concrete service and pathwise proof remain open. Integer partition, overflow split, load-3 menu examples and rank checks passed. Peak RSS 9.37 GiB. No additional complete price yet.



**15 December · Lean verification.** The physical split reaches allPagesFit. The screened failure laws, common coins, reverse tape, tag, radius and Warm reductions passed on their stated hypotheses. The workbook retains the old calculation for reference.

**15 December · [Paper assembly and checklist](archive/Uniform2754ChainAssembly.md).** The [verifier descent](archive/Uniform2754ChainNonmixedFixDescent.md) covers the degree-zero boundary. [Coin sampling](archive/Uniform2754ChainNonmixedFixCoins.md) now uses a common maximum length. [Terminal transfer](archive/Uniform2754ChainDueTransfer.md) includes the distinct tag invariant and [radius](archive/Uniform2754ChainRadius.md) comparison. The 77-label scalar check passes without a binary table.

**15 December · [Whole argument](archive/Uniform2754ChainAssembly.md).** The [physical invoice](archive/Uniform2754ChainMixedFixCoverage.md) removes one retired cost. The forecast now sums twelve current lines and checks against both running totals. The [higher-load audit](archive/Uniform2754ChainDirectFixGap.md) covers all 129 rows. The [terminal cross-check](archive/Uniform2754ChainFootprintDue.md) confirms the cost rounded up to 117.578906 μG.

**15 December · [Screened opening](archive/Uniform2754ChainOpening.md).** The projected scan matches on all 1,872 one-step cases. Duplicate screens retry at the owner. [Program audit](archive/Uniform2754ChainNonmixedFixProgram.md) updates the cutoff loss. The quarter and restart checks and Warm support replay are included in the [price audit](archive/Uniform2754ChainRimPostLagInputs.md).

**15 December · [All three-role cases](archive/Uniform2754ChainWholeThree.md).** The independent partition check reproduced 2,025 rows, preserving all reserves. The preferred route has +610.786 μG room. Its mathematical transfer and exact numerical replay remain under review.

**15 December · All 26 terminal rows.** The corrected estimate consumes 3.346579 μG more. The [ordinary comparison](archive/Uniform2754ChainRimPostLagFiveAudit.md) is now the main risk. *(The checklist risk table, "Risk first", has no item for the ordinary comparison.)*

**15 December · [Higher-load replacement](archive/Uniform2754ChainRimPostLagHigh.md).** The simpler high-load comparison costs another 6.071 μG. Both late tables reproduced. The [grouped terminal calculation](archive/Uniform2754ChainDueAudit.md#current-grouped-replay) is running. With all other prices held fixed the main scenario can pay 603.941 μG for its replacement of the 114.232 μG entry. *(Checklist 2.1.2: terminal is reserved at 117.578906 μG, the figure this log already gives in its "Whole argument" entry above.)*

**15 December · [Open terminal correction](archive/Uniform2754ChainDueAudit.md).** The 114.232 μG estimate needs marked prices. The main scenario has 610.012 μG available for the entire replacement if all other prices hold. [Reader order](Uniform2754ChainCausalReader.md) and [separate missing-pair argument](archive/Uniform2754ChainServiceAudit.md) on paper. *(Checklist 2.1.2: terminal is reserved at 117.578906 μG.)*

**15 December · [936 late rows](archive/Uniform2754ChainRimPostLagLate.md).** Replaced the archived 910.307 μG once with 824.392 μG. Conditional margin **+495.780 μG**. Full late continuation leaves **+311.245 μG**. [Separate missing-pair accounting](archive/Uniform2754ChainClock.md) uses one tick from the key-generation floor. No numerical credit for cutoff probes. *(Checklist 2.1.1: late is booked at 1,144 μG; the older-target 824.391792 route is not used.)*

**15 December · [Terminal reruns](archive/Uniform2754ChainDueAudit.md).** Four sampled loads reproduced. The [service audit](archive/Uniform2754ChainCompactWindowLedgerOwnerMask.md) shows why a fixed fallback on the whole class is insufficient. The planned service must use realized issuance history and preserve passive answers within each comparison. No additional fee identified yet.

**15 December · [Price inventory](archive/Uniform2754ChainRimPostLagInputs.md).** Sorted by mathematical risk. [Two top marks](Uniform2754ChainGroup.md) suffice to fix the digest game while keeping private inputs averaged. [Boundary work](Uniform2754ChainBoundary.md) identifies missing release and service obligations. No change to the conditional margin.

**15 December · [Budget transfer](archive/Uniform2754ChainAllBudgets.md).** The +409.865 μG remains conditional. The [ticket comparison](archive/Uniform2754ChainRimPostLagTickets.md) and [upper rates](Uniform2754ChainUpper.md) identify their required assumptions. The archived late costs and joint execution comparison are being checked before bulk replay.

**15 December · [All 25 mixed loads](archive/Uniform2754ChainCompactWindowLedgerFiveD.md).** Six tables reproduced. The ordinary branch uses 1994.655 μG including both reserves. The [combined forecast](#current-mathematical-forecast) has +409.865 μG room with the stopped carrier or +171.478 μG with first-direction pairing. The uncredited dormant adjustment is 34.305 μG. No end-to-end Lean claim.

**15 December · [Owner schedule](archive/Uniform2754ChainOwnerSchedule.md).** The three full schedules take 686, 326 and 257 events per owner. [Clean checks](archive/Uniform2754ChainCompactWindowLedgerOwnerClean.md) are covered on nonexceptional draws. The retry policy still needs to match the screened model. [Conditioning](archive/Uniform2754ChainSecretFiber.md), [execution comparison](Uniform2754ChainDiscrepancy.md) and [incomplete cases](archive/Uniform2754ChainRimPostLagGapOwnership.md) have separate notes with their remaining premises.

**15 December · [Local conditioning](Uniform2754ChainConditionalLocal.md).** The [exposure argument](Uniform2754ChainExposure.md) and [five marks](archive/Uniform2754ChainMarks.md) identify the correct order of averaging. The old uniform input after fixing local failures is insufficient. [Unpruned prefix checks](archive/Uniform2754ChainRimPostLagGap.md) fit 482 μG. [Exact arithmetic](Uniform2754ChainCompactWindowLedgerFiveCubic.md) matches all 375 direct substitutions. No budget change.

**15 December · [Five-date ordinary calculation](archive/Uniform2754ChainCompactWindowLedgerFiveC.md).** The stopped carrier leaves +404.935 μG including 482 μG for incomplete rows. With higher allowances it leaves +353.878 μG. [372 independent comparisons](archive/Uniform2754ChainRepairPhysicalLow.md) matched. [E4 adaptive second prediction](archive/Uniform2754ChainAdaptivePair.md) is available on paper for fixed slots. The actual trace assignments remain open.

**15 December · [Direct residual comparison](archive/Uniform2754ChainResidualSummary.md).** All 25 loads have both complete and incomplete charges. At the same ordinary forecast, [room](#current-mathematical-forecast) is +309.241 μG using the stopped carrier or +70.855 μG using pairing alone with ordered sizes through ten. The plain route falls short. No additional triple savings are counted. The mixed extrapolation and archived incomplete suffix remain open.

**15 December · [Stopping at departure](archive/Uniform2754ChainRepairPhysicalCarrier.md).** The two carrier arguments save 293.665 or 328.263 μG on the same higher-load rows. The control replay reproduced both reference tables. [The new comparison](#current-mathematical-forecast) removes the provisional residual so that the complete and incomplete rows can be added together once. Repeated Lean jobs remain paused pending the mathematical comparison.

**15 December · [Late replay](archive/Uniform2754ChainRepairPhysicalEndReview.md).** The same 27–36 and late extra columns now cost 17.630 μG in the model. A direct check on six triples confirms the normalization. [Current forecast](#current-mathematical-forecast) also includes the first mixed ordinary projection. Outstanding marker interactions remain unpriced in that total.

**15 December · [First later use](archive/Uniform2754ChainPostEnvelope.md).** After fixing the circular support, the position-by-position pilot overspends the entire margin. Grouping positions brings the load-20 increment to 87.337 μG, still a major risk. The [common suffix scenarios](#common-suffix-scenarios) now use the existing terminal shape envelope and the seven-ray omission estimate. Their totals still precede the outstanding mixed and later charges.

**15 December · [Common suffix](#common-suffix-scenarios).** All 129 early rows have alternatives with the same suffix model. The [later support calculation](archive/Uniform2754ChainPostSupport.md) isolates the exceptional tenth layer. A pressure test charging every possible repair even when unused was expensive. The next calculation must distinguish which tests are actually required. The optional post replacement is excluded pending the subgroup correction.

**15 December · [Summed slot correction](archive/Uniform2754ChainInsertionReview.md).** Two eligible dates can share one word. Charging both increases the 25-load split calculation by 2.265 μG. The [forecast](#simpler-route-under-review) includes this correction and preferred departures, with no Jensen improvement. Mixed and later-repair costs remain open.

**15 December · [Right endpoint review](archive/Uniform2754ChainRightReview.md).** The outer pair and current direct role require disjoint prefixes. The ten-bit averaging argument applies to the uniform exterior weights after pointwise pricing. [Early overflow and omissions](archive/Uniform2754ChainRepairPhysicalPositive.md) together cost 3.897557 μG in this model. The [forecast](#simpler-route-under-review) includes that cost. The new right split is still being priced.

**15 December · [Simpler mathematical route](#simpler-route-under-review).** This version dispenses with the partial-word witness, reflection, inner-quarter and exact-population shortcuts. The target maximum leaves 112.615 μG before outstanding charges, conditional on three deductions. The earlier positive pair calculation allows at most one relevant label per short distance before additional departures. See the [argument and scope](archive/Uniform2754ChainPrefixReview.md).

**15 December · [Matched deductions](#matched-ordinary-deductions) and [terminal comparison](archive/Uniform2754ChainTerminalReview.md).** The aggregate now separates gross prices, three conditional reductions and the remaining spendable room under each scenario. All 17,900 terminal values matched an independent integer calculation to relative tolerance 10⁻¹². [All 19 window configurations](archive/Uniform2754ChainRepairCompactProgress.md) have passing representatives. Bulk verification is deferred while the math is reviewed. A sample does not certify the unrun parameters.

**15 December · [Combined mathematical stress test](#joint-stress-test-before-revised-credits).** Reconstructed ordinary and residual charges from the same 25 loads and removed all inherited ordinary credits. The full-direction padded history case leaves 76.008 μG before extra post allowance and 61.098 μG after it. The reference early argument falls short in both scenarios. The [late review](archive/Uniform2754ChainLateReview.md) includes an independent count for successive covers and an exact 6.942 μG allowance for keeping 14 spare labels under the physical cap. Verify the positive prefix decomposition, the revised exposure rates and the mixed bill before using this as a proof price.

**15 December · Mathematical review before bulk verification.** [Current costs and break-even table](#mathematical-risk-and-break-even-cost) reconcile the compact forecast independently. The ordered continuation is needed even at the existing price. The alternative early estimate replaces that charge. It is not an extra credit to combine with a second estimate. Lean checks now include selection of a departing owner whenever available and the corrected prices for remote cases. The combined price of those changes remains open. The [job report](archive/Uniform2754ChainRepairCompactProgress.md) tracks source-matched arithmetic only. Bulk replay has been reduced to one representative per remaining configuration until the math is settled.

**15 December · Departure correction and [compact job report](archive/Uniform2754ChainRepairCompactProgress.md).** The earlier prefix, local left and right prices and terminal transport now have proofs that retain departure directions. Middle and late invoice integration remains open. The grade-zero fourth slot agrees with the numerical model. The ordered count reaches a rolling inequality, with its numerical certificate still outstanding. The compact report counts only checked sources published here.

**15 December · Compact calculations and departures.** [Compact endpoint replay](archive/Uniform2754ChainRepairPacked.md#compact-endpoint-replay) matches the integer reference on 268 products. Lean replay is underway. The new departure indicator preserves the selected physical weight and tracks visits at previously unassigned departures. The adjusted tariff has a local proof. Its application to the full schedule remains open. Neither the provisional tariff nor the ordered history trial is credited here.

**15 December · Endpoint and all-load interfaces.** [Delivered](archive/Uniform2754ChainRepairPacked.md#current-verified-interface) gives an endpoint bound for every successful run with the required model inputs. All three group sizes passed sample calculations. The largest pilot peaked at 12.60 GiB. [All-load integration](archive/Uniform2754ChainRimPostLagStride.md) accepts either target set. Pricing the residual histories remains open. PhysicalRollup reduces the schedule count to local bounds.

**15 December · Selected group checks.** All 14 individual prices and both schedule guards passed. The marker restrictions for residual histories remain open. Window selection now bounds every displacement for the configured rates and spans. The physical archive calculation includes the whole-slot waiver and excludes duplicate direct branches.

**15 December · Rounded targets.** Lean checks the pool inequality and the arithmetic of all 25 targets. The measurements still need proofs against those targets. The selected forecast now leads this page. Packed comparison, clipping, shifting and starting positions passed. The remaining generator work includes the price formula, the window maximum, the bank lookup and the convolution.

**15 December · Generator and transfer checks.** [Rolling input generation](archive/Uniform2754ChainRepairPacked.md#rolling-input-generation) passed a 1,993-row pilot in 48.33 CPU seconds at 12.41 GiB. The transcript link is verified. The packed arithmetic and concrete weights still need proofs. Traffic.scheduledFour covers six finer groups. Account.complete bounds the physical event by a weighted archive sum given the opening and terminal conditions. Counting that archive remains open.

**15 December · Individual endpoints.** The [48-bit cap check](archive/Uniform2754ChainRepairPacked.md#individual-endpoints) covers each endpoint needed for convolution. Two fixture batches passed. The 129 rounded charges are unchanged. Direct generation reached the memory guard at 64 rows, so compact inputs are still open. Ordered histories have a terminal average bound with explicit factors. The full weight across records remains open. ClusterPhysical applies the mixed tariff for the 28/7/17 group given eligible prices and scales.

**15 December · Table connection.** BandInputs.total now bounds the mathematical sum by the decoded result, conditional on the header, rate and domain checks. The ordered transfer verifies the rolling counts. ClusterDispatch handles disjoint groups and their complement. All 25 loads now include mixed measurements. The [finer grid trial](#finer-grid-trial) reports the additional room separately.

**15 December · Packed totals and physical histories.** [The packed replay](archive/Uniform2754ChainRepairPacked.md) verifies all sixteen scalar totals for successful guarded runs. Seven benchmark batches passed, peaking at 10.47 GiB. Input certification and the SharedBand link remain open. PhysicalDispatch covers regular samples by ordered assignments. Their aggregate price and opening conditions still need proofs. ClusterInvoice permits a single charge in the middle. The forecast does not credit the ordered trial in the base case.

**15 December · Integer replay and joint budget.** The [integer interval replay](archive/Uniform2754ChainRepairInteger.md) reproduced all 129 rounded rows. Lean checks the reduced set of positions and rounding rules. Joint.applied checks the smaller plan with the alternative complete history budget subject to the physical comparisons. ClusterChain connects successive post charges to the initial bill given local bounds. The joint physical inputs and actual numerical evaluation remain open.

**15 December · Tile pricing.** Lean checks the [relative counting rule](archive/Uniform2754ChainRepairFullRelative.md) inside the existing price calculation. A separate numerical replay matched every printed coefficient. Remaining work includes computing these coefficients with certified rounding, covering the selected start groups, and checking the packed arithmetic. ClusterPilot checks the integer comparison on a sampled 8 by 4 table. The table values themselves remain conditional.

**15 December · Compact coefficients.** [Relative displacement](archive/Uniform2754ChainRepairFullRelative.md) suffices for the overlap bonus. Lean checks translation and removal of dominated vectors. All 1,983,432 numerical slot counts matched direct reachability. Still needed are the executable calculation, certified input generation, and a complete size and timing check.

**15 December · Packed history pilot.** [All 2,041 nonempty starts](archive/Uniform2754ChainRepairFullPilot.md) passed four Lean comparisons for one length-seven rate and side. Peak 3.006 GiB, CPU 47.669 seconds. Scaling gives 2.25–3.43 CPU-hours for the smaller recurrence alone. The packed arithmetic still needs proof and a compact source of coefficients. The prefix allowance estimate and mixed tests remain separate from the total.

**15 December · Smaller replay and grouped bounds.** SharedBand checks both prior group sizes. FoldPlan verifies the 501,754,277 ticks from the smaller replay. [PhysicalBill](archive/Uniform2754ChainRepairPhysicalAudit.md) allows reallocating the total across early and grouped endpoint costs. Replacing the ordered calculation with the coarse estimates fails by a large margin. [ClusterFold and ClusterHits](archive/Uniform2754ChainCompactWindowRolling.md) handle successive later events given the input bounds. Their aggregate cost depends on how often each count occurs.

**15 December · History assumptions.** The physical audit splits the 1,509.279441 μG fixed part of the 1,798.639720 history forecast into early complete histories (813.937123), endpoints (695.323408) and pruning (0.018909). All three are already charged. The figures still need justification from the actual executions. Three-marker histories at depths 5–7 account for 504.40 μG and endpoints 27, 28, 29 and 32 account for 577.19 μG. These are the priorities alongside the 289.36 μG partial-history calculation. The mixed four-event pilot remains excluded pending a check of negative coefficients.

**15 December · [History verification is a blocker](archive/Uniform2754ChainRepairThroughput.md).** The direct implementation of the grouped replay projects to roughly 280 CPU-hours and 5.3 GB of literal inputs. It would leave 477.678282 μG if implemented. The goal is to reduce how many rows need checking and derive coefficients from shared formulas. The 519.445054 μG forecast assumes the more precise 85-choice prices and does not imply a feasible runtime.

**[Census.combined](Uniform2754SmallPinPeak.md)** checks the count-based table with the extra counter. The ordinary branch also checks the two right-hand position tests given the label classification. Mixed histories with several later events and the actual numeric entries remain open.

**15 December · Integer counter integrated.** [Meter.masked and Meter.paidCredit](Uniform2754SmallPinPeak.md) connect the capped counter to the filtered scan and the marker counts through time 35. The exact 20-companion pilot checks the supplied slopes for positions 1–9 at age 10. Remaining work includes establishing the actual slopes, applying the scan to each row and checking mixed and repeated histories.

The 16-start alternative would leave 491.536937 μG while reducing replay work. The forecast still uses the 85-choice plan. Pick between them after estimating the complete grid cost. *(Neither CHECKLIST.md nor docs/TOP_OF_CHAIN.md has an item for this choice.)*

**15 December · Fewer long windows and corrected right branch.** Trim prices 85 long choices. Its sum and conditional reduction passed Lean. The remaining grid has 510 long and 216 short checks before any further grouping. [rightCap](archive/Uniform2754SmallPinMasks.md#right-branch) now bounds the correctly ordered right branch. The later-return table includes that correction for single misses. Mixed cases remain open.

**15 December · Narrower history windows and terminal positions.** All 129 proposed prices reduce the history forecast by 115.226217 μG. Lean checks the sum and the conditional reduction. Numerical entries still need certification. [The terminal tests](archive/Uniform2754SmallPinMasks.md#terminal-position-tests) cover labels on and outside the central pair given their classification. We are checking the age-10 ordering on the right branch. Its estimated correction for single later misses is at most 0.022 μG over the first seven measured loads. Mixed cases are open.

**15 December · Tighter prices on both branches.** [Census.cheapTable and discountInvoice](archive/Uniform2754SmallPinMasks.md#a-second-price-for-labels-with-no-later-constraints) can use the lower of two verified prices for each eligible label. They still need numerical inputs and eligibility proofs. [Shared history calculations](archive/Uniform2754ChainRepair.md) now reuse one prefix across lengths and a common grid for long rows. No new numerical saving is assumed.

**15 December · Count-based tables.** [Census.table and Census.filteredTable](archive/Uniform2754SmallPinMasks.md#reuse-across-histories) passed Lean. Both allow the recursive calculation to reuse counts across histories. The second also subtracts the selected label’s allowance. Prices must cover every label in the group, and stopping costs still need a uniform bound. The [mixed-case pilot](archive/Uniform2754ChainRimPostLag.md) remains separate from the forecast.

**15 December · Both scan cases checked conditionally.** [SiteTable and groupTable](archive/Uniform2754SmallPinMasks.md) connect individual prices to the two block bounds. The ordinary case includes a separate right branch. Numerical tables, overlapping group capacities and continuation credit still need proofs. The 21 GapClip modules now accompany the earlier-history calculation. The existing forecast already includes its cost.

**15 December · Position and resource checks.** [Trail.sitePrice](archive/Uniform2754SmallPinMasks.md) accepts the weaker geometry premise in the combined module and reaches the physical cutoff at time 35. PilotExact verifies the spacing and integer rate formula. Certify the continuation values and the treatment of multiple later events next.

**[Production history replay](archive/Uniform2754ChainFootprintFullApple.md)** passed 945 of 945 modules on a warm build. CPU was 2.4984 hours. One job crossed the planning threshold at 12.837 GiB. It needs a smaller concurrent partner. Final size and clean timing remain open.

**15 December · Weighted local estimates.** [The checked chain](archive/Uniform2754SmallPinMasks.md) now passes from physical free intervals through the spaced recurrence to the scan's LocalSum, conditional on the child-price inequality and necessary position tests. GapLoadPlan checks the sum of the scheduled 129 rows. Their individual upper bounds remain open. The [later-return pilot](archive/Uniform2754ChainRimPostLag.md) reports complete loads only.

**15 December · All lengths replayed.** The 129 rows project **350.17 μG** of room before the separate late saving and **431.11 μG** after it. This earlier scenario precedes the restored history cost in the combined forecast. Later-return changes remain outside those totals. BlockMass and RowTotal now check the weighted sum over positions for one depth given a free interval. RampPrice checks the scan recurrence assuming the local estimates. Supplying those estimates and checking their numerical prices are open.

**15 December · Shared history at all depths.** [SharedCut and RankPrice](archive/Uniform2754SmallPinMasks.md) check the common rank, first endpoint and conditional sum over ranks for ages from two. The short and middle replay now uses the strict earlier limit already present in the split. GapLoadFinal reduces the prefix obligations to counts. Numerical certification and mixed histories remain open. No pilot saving for the middle cases is included.

**15 December · Later positions and first event.** [Position tests](archive/Uniform2754SmallPinMasks.md) now cover the ten-layer case and both later start ranges. FirstCut checks a free interval ending at the earliest scheduled use, marker endpoint or chosen horizon. The history reduction now accepts a numerical receipt through either a word or a root calculation. Computing and checking the remaining sums and mixed histories is open. No forecast change.

**Resource measurement.** All 49 history sources passed on Apple with 1,479.77 successful CPU seconds and a peak of 11,849,908,224 bytes. The raw log includes the earlier planning guard stop. Schedule the largest file with a smaller partner. This replay covers a subset of the planned submission.

- [x] [Leaf threshold and upper rows](Uniform2754FinalAdaptive.md). The streamed leaf calculation meets the one-position threshold with fixed inputs. Six of the seven joint estimates use unchanged upper rows.
- [x] Seven joint estimates under the original table law for each fixed packet draw, including the actual bases and requests.
- [x] Visit equality and upper-layer agreement when the leaf flags coincide.
- [x] Exact streamed decision for all inputs, including unequal child lengths, repeated values and exhaustion. Group stability holds conditional on matching the owner decisions.
- [x] Stopped prefixes. If records are prefixes and the driver requests no more data, its decision matches the streamed visit given consistent full lists and upper responses. Repeated values are retained.
- [ ] [Driver checklist](Uniform2754FinalAdaptive.md). Establish these hypotheses for physical queues, including the separate duplicate check and fuel. Rebuild downstream imports and assemble the selected prices.
- [ ] The main pricing uncertainty is the joint effect of preceding timestamps and later marks. The high profile is a sensitivity test. Check by count and geometry before changing the forecast.
- [ ] [History calculation](archive/Uniform2754ChainRepair.md). All 129 × 26 numerical cases were reconstructed. Separating maxima and including the rare first price costs about 3.213 μG in this comparison. Keep the exact short recurrences for lengths 1–6. This change is under review.
- [ ] [Early and late interactions](archive/Uniform2754ChainCompactWindow.md). The earlier adjustment is included in the last forecast row. Finish the coupled later-return comparison on actual histories. The proposed pointwise ordering reverses in some cells. No additional savings credited.

- [x] [Ring refresh](Uniform2754FinalAdaptive.md) on each failure pattern. The owner roots still require a separate comparison.
- [x] [Compact layout](archive/Uniform2754ChainFootprintLayout.md) passed the helper and all six production modules on macOS. Source savings of 1,555,670 bytes on those files. Peak memory was 5.724 GiB and CPU time totaled 81.27 seconds. Combined source and downstream replay remain open.

- [x] The [direct symbolic comparison](archive/Uniform2754ChainRimWarm.md) covers both refinements with grouped masks. Check the numerical inputs and rebuild the selected overlay before crediting the result.
- [ ] Before the window, account for earlier repairs that affect the first choice. After the window, justify the price for later tests without assuming the first-miss condition. One local estimate was 45.41 against 16. This is a local discrepancy, not a measured change in the total.

- [x] [Execution comparison](Uniform2754FinalAdaptive.md) permits two predictions made at different times for the same charge. Exchange.stable handles the two uniform factors without a uniformity assumption on the packet sample.
- [ ] Instantiate these generic lemmas on actual reads and prove the retained payoff comparison.
- [x] [High-load moment bound](../src/Uniform2754ChainMomentEnvelope.lean) reduces distinct-label costs to a recurrence using three cumulative counts.
- [ ] Establish those counts for each partial history and integrate with the physical prefix distribution.
- [x] [Direct rate refinement](archive/Uniform2754ChainRimWarm.md) proved the local delay and class counts. The old rate remains valid in fallback cases.
- [ ] Integrate with the actual selection policy and certify the combined numerical tables before crediting the alternative.

- [x] [Ten terminal classes](../src/Uniform2754SmallDueTenBill.lean) suffice for the eligible-label calculation.
- [ ] Supply the numerical class bills and prove the physical inputs. The final page theorem still takes Screened, a high ceiling of 2732.58277 and a combined ceiling of 6237.8397285.

- [x] Rank catalogue passed all 176 checks in 47 modules. The matching source hashes used 1,271.13 CPU seconds and peak RSS of 11.00072 GiB. Schedule the largest separately.
- [x] [Grouped terminal sum](../src/Uniform2754SmallDueCoarse.lean) proves that checking the grouped price is sufficient. Actual prices by group still need to be supplied.
- [x] Template test passed three real price pages with original imports, peak 9.50 GiB. Grouped replay is separate.

- [x] Terminal selection suffices for the joint and standalone guard. Label independence applies outside the selected labels and fixed center set.
- [x] Left and right support under the no-late-appointment condition and right price through step 36 passed.
- [x] [Binomial grouping](../src/Uniform2754SmallDueBinomial.lean) replaces a subset sum by one count per class with identical fees and statistics.
- [ ] Connect these checks to the full terminal selection sum, including appointments at 45. The projected 64.94 saving at cut 40 still needs its physical proof. *(Checklist 2.1.6: Lemma D is on paper and the cut 40 and 44 tables are regenerated; the checklist does not price the 64.94.)*

- [x] CH12 full replay passed 596/596 after a guard retry. Peak 12.83 GiB, 4814 CPU seconds across successful runs. Reserve memory before scheduling a second job.
- [x] Adjacent endpoint combines immediate and deeper costs in the unbooked case. The all-load forecast charges 61.613356 for this change.

- [x] CH14 storage replay passed 13/13 with the existing directory. Peak 6.38 GiB. Saving 7,078,223 bytes before import qualification.
- [x] [Duty indexing](../src/Uniform2754SmallDueExact.lean) proves that the entered set and surviving count suffice at the final step with a fixed preceding choice.
- [x] [Duty arithmetic interface](../src/Uniform2754SmallDueApply.lean) removes the individual path comparisons from the remaining sum checks.
- [ ] Prove the grouped totals and their aggregate bound. The duty estimate remains conditional.
- [x] CH13 plan bridge and the 500-node pilot passed against the real imports.
- [ ] Check the production roots and the packed representation at scale.
- [ ] Close the forced and unforced right endpoint cases, including the grant count and terminal cutoffs.

## Reference calculation before these changes

Higher room is better. Arithmetic check reconciles the full pool with the signed sum in [ChainRim.signed](../src/Uniform2754ChainRimLedger.lean). The total ceiling is 6,237.8397285 raw μG. The retained estimate of 1,125.309411546 includes the 0.123 truncation fee. The outside estimate of 2,501.061374007 replaces 2,237.479111 in the older comparison. Only the excess over 2,237.610 goes into the signed formula. Prices remain conditional.

| D1 scenario | D1 raw | Room raw | Room scaled |
|---|---:|---:|---:|
| Central | 2,190.30500 | 421.163943 | 460.838807 |
| Short lag | 2,439.28200 | 172.186943 | 188.407452 |
| Individual ceiling | 2,732.58277 | -121.113827 | -132.523101 |

Largest D1 that fits at these prices is 2,611.468943.

Outside 2755.595 gives central room 166.630317 and short-lag room -82.346683 raw.

Outside 2850.495 gives central room 71.730317 and short-lag room -177.246683 raw.

The two higher outside prices are sensitivity tests of a positive cover argument under extra spacing assumptions. No forecast is credited as an unconditional Lean price.

- [x] [Rim arithmetic](../src/Uniform2754ChainRimAccepted.lean) transferred to the retained fee.
- [x] [Unclipped counts](../src/Uniform2754SmallDueShare.lean) transferred through the common panel arithmetic.
- [x] [Transfer all seven early duty steps and the first loss](../src/Uniform2754SmallDueLedger.lean) with exact age-one and age-two counts and a bounded age-three count. The remaining hypothesis is AtSeven.
- [x] [Group the last two duty cases by activation counts](../src/Uniform2754SmallDueSeal.lean). The incoming bit, missing mask, admissible label histories and assignment of helpers remain explicit.
- [x] Add the fourth rate tier for marked outer labels.
- [x] [Combine the five retained bands and the outside cost](../src/Uniform2754SmallDueBalance.lean) using one guide. Inputs are conditional. The outside price here includes the whole baseline.
- [x] [Reuse the existing paired calculation](../src/Uniform2754SmallDueTicket.lean) for a single mask and a continuation indexed by marks and surviving centers.
- [x] Transfer final receipts through the adjusted return times and the paired table. The price inputs are unitsChecked, including the individual menu bounds.
- [x] Prove the terminal position exclusions for actual covers and the prefix restriction for later visits.
- [ ] Supply MenuChecks and evaluate the resulting duty sum. [Detailed retained checklist](archive/Uniform2754ChainRim.md).
- [x] [Positive recurrence for a covered interval](../src/Uniform2754ChainCompactWindowPlan.lean). Its rates and interval hypotheses still need to hold on the physical histories.
- [ ] Supply numerical evidence for the [direct panel checks](../src/Uniform2754ChainRimDirect.lean) on the same guide.
- [x] [D1 physical history reduction](archive/Uniform2754ChainRepair.md) through per-label seed sets. Population pricing is open.
- [x] Reduce interval prices to local bounds and the arithmetic trace.
- [ ] Close the outside estimate for overlapping repairs and the late edge.
- [ ] Verify the D1 population sum and re-evaluate the pool with checked inputs.

## Earlier model comparison

Lower direct cost and higher room are better. Under the alternate R2 forecast of 2,121.512369 and 3,362.788523 unscaled, the provisional direct ceiling is 13,451.842705 scaled μG. Subtract the direct cost once. The mean must separately fit 31,078.74138. This assumes we replace the fixed direct comparison and the two forecast prices hold. The workbook's 1,432.28 uses different prices and is a separate scenario.

| Model | Mean | Direct cost | Room μG |
|---|---:|---:|---:|
| Corrected uncompressed, W 48 | 26,521.64 | 12,919.23 | 532.62 |
| Population 8, W 12, endpoint interpolation | 26,187.99 | 12,791.39 | 660.46 |
| Population 9, W 12, endpoint interpolation | 25,870.08 | 12,456.06 | 995.78 |
| Population 9, W 12, template experiment | 26,175.68 | 12,686.92 | 764.94 |
| Population 9, W 12, template with paired endpoints | 26,115.21 | 12,626.12 | 825.73 |
| Integer replay including roots, population 9 | 26,119.89 | 12,628.38 | 823.46 |

The paired model uses blend 1, population 9, tolerance 0.004. It models 10.22 MiB before indexing and 15,603,443 edges. The templates use tighter rounding at the high endpoint because a row with few eligible owners can borrow that endpoint. To reproduce, run `python3 -B uniform2754_small_mix.py /tmp/chain3.rows` after generating the reference rows.

Increasing the lane limit to 50 and storing 18 fractional bits per prototype projects 839.62 μG at 9.75 MiB before dense indexing. The separate arithmetic pilot still uses the 48-lane format. The 40-lane test exceeded the budget.

The experiments are alternatives. The template experiment models 12.03 MiB before dense indexing and 13.06 MiB in a separate dense round trip for this component alone. Neither experiment certifies all rows or measures a complete submission. No new workbook credit. See small sweep and [reference](archive/Uniform2754Chain.md).

The integer replay checked 338,272 states across 66 lanes, covering 14,891,129 weighted edges. The 823.46 μG is conditional on the two forecast prices and the remaining proofs. Do not add it to the workbook. The change from 825.73 costs 2.27 μG.

## Lean progress

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current) Module and theorem names in this section and in the transition checklist below refer to the private tree unless a link to `src/` is given; most are not on public main and are not listed in `tables/EXCLUDED.csv`.* [Catalog counters](archive/Uniform2754RowProgress.md) count full groups separately from partial threshold work. The second computation has 338,272 endpoints. The first load has 39 of them. A full row covers threshold positions and a full load covers price comparisons. Neither count is a percentage of the whole proof.

## Full transition checklist (2,753 fallback line; as of 16 December or earlier)

- [x] CH1 Fix the common target. Bound physical owner paths, preserve quiet mass and prove the joint product comparison. [History notes](archive/Uniform2754ChainHistory.md)
- [x] CH1 Prove cohort flow, four whole-profile upper bounds, and both terminal quotes at W 12.
- [x] CH1 Group assignments by ordinary and recently eligible entrant counts and carry the prefix through. [Grouped step](../src/Uniform2754ChainHistoryGroupStep.lean) assumes a representative row bound.
- [x] CH2 Local empty-mask and lane identities, induction conditional on Step, terminal interface and normalized root.
- [x] CH1 [Reduce to active-only representatives and prove destination counts](archive/Uniform2754ChainHistoryGroup.md).
- [x] CH2 [Discharge the step given the catalog and full endpoint certificate](../src/Uniform2754ChainDetailedSeal.lean).
- [x] CH2 [Prove the two weighted comparisons](../src/Uniform2754ChainDetailedLedger.lean) conditional on the archive checks and the other screened prices.
- [x] CH2 [Connect root to both replay totals](../src/Uniform2754ChainBinsReplay.lean) conditional on the per-cell receipt.
- [x] CH2 [Pooled comparison](../src/Uniform2754ChainBinsLedger.lean) conditional on receipts and screened prices. D2 is the ordinary term capped at 4,980 and D1 is the deep term capped at 2,731. *(Checklist 2.4.2: with warm at the proved 958.920, the ordinary price 4,984.731 already exceeds this 4,980 cap.)*
- [x] CH3 Local packed arithmetic and template decoding pilot. One ordinary state checked across 66 lanes given its input data.
- [x] CH3 [87-state arithmetic panel](archive/Uniform2754ChainCompact.md) on 4,275 supplied edges.
- [x] CH3 [Mixed ordinary pilot](archive/Uniform2754ChainCompactMix.md) including 348 detailed edges and 114 spill contributions on 66 lanes.
- [x] CH3 [Exact mixed endpoints](archive/Uniform2754ChainCompactEnd.md). All 330 comparisons checked on supplied rows. All compressed pages round-tripped in 15.35 MiB.
- [x] CH3 Generate outward-rounded witnesses and check every comparison with native integer arithmetic.
- [x] CH3 Prove that [plain and marked row checks](../src/Uniform2754SmallBlob.lean) imply the physical matrix bounds. [Fused evaluation](../src/Uniform2754ChainBinsFastResult.lean) proved equivalent.
- [x] CH3 [First full physical row](../src/Uniform2754SmallFirst.lean) verified at width 16, block 2, one follower, no arrivals. Peak 9.25 GiB.
- [x] CH3 [One mixed state](../src/Uniform2754ChainCompactFullMixed.lean) verified across 132 endpoint tests.
- [x] CH3 Verify shapes 0 and 1, all 44 requests.
- [x] CH3 Ordinary shapes 2 and 3 passed. All four ordinary shapes are now covered.
- [x] CH2 Both marked shapes passed. All 392 requests, 300 bands and 34 groups are verified.
- [x] [Pass the catalog and the load and support proofs to the pooled comparison](../src/Uniform2754SmallPanelAssembly.lean). The remaining inputs are price pages and screened costs.
- [x] Replace 50.45 MiB of literal profiles in an isolated build. Compared all four generated tables with the originals and replayed both Verified proofs at both loads. The production imports still need switching.
- [ ] Compress the run and high tables and measure the full import closure again.
- [x] CH3 [Prove the packed comparison](../src/Uniform2754SmallCharge.lean) and [group nonterminal prices](../src/Uniform2754SmallPanelGroup.lean).
- [x] CH11 [Group successor support checks](../src/Uniform2754ChainSupport.lean). The general theorem passed with full imports. All 567 page applications also passed.
- [x] CH3 [Load 358 matrices and the price archive](archive/Uniform2754ChainCompactWhole.md). Together these use 14,020,424 source bytes.
- [x] CH3 [Check four selected comparisons in Lean](../src/Uniform2754ChainCompactFullPilot.lean) against the stored tables.
- [x] CH3 [Check all 1,302 root entries and the direct weighted sum](../src/Uniform2754ChainDetailedFinish.lean). The pooled theorem still requires Checks and screened prices.
- [x] CH3 [Verify the complete first load](../src/Uniform2754ChainCompactFullFirst.lean) and [prove later widths interchangeable](../src/Uniform2754SmallReuse.lean) for blocks 5 through 10.
- [ ] CH3 Verify all remaining load comparisons in Lean and link them to the stored root prices.
- [ ] CH3 Measure source and replay costs including indexing.
- [x] CH4 Prove scalar factor propagation and convex endpoint inequality.
- [x] CH4 [Connect the grouped physical price to endpoint quotes](../src/Uniform2754SmallQuote.lean) given local and overflow prices. Includes the signed one-arrival adjustment.
- [x] CH4 [Scalar receipt reduction](../src/Uniform2754SmallFinish.lean) from prices, coverage and a terminal inequality. Integer scalar audit compares 15,624 entries at 244 fractional bits. Peak relative difference 2.1e-14.
- [x] CH4 Count 28 scalar arithmetic at all widths. Low survivor counts supplied, high counts derived using the polynomial.
- [x] CH4 [Replay all 28 populations and assemble the scalar certificate](archive/Uniform2754Small.md), conditional on the six low histograms.
- [x] CH4 [Discharge LowMass and prove the scalar fallback](../src/Uniform2754SmallCertified.lean) across all 35,410 thresholds. The six physical histograms are now checked.
- [ ] CH4 Connect cutoff pricing, scalar table, interpolation and lane truncation to the actual solver.
- [x] CH4 Expand selection coefficients and prove convexity with overflow, plus interpolation after contraction for a common destination endpoint.
- [x] CH5 Prove rank threshold expansion for covered slots.
- [x] CH6 Recover single-slot prices from the four stored profiles.
- [x] CH7 [Per-slot departure and survival counts](../src/Uniform2754ChainCount.lean). Production uses the packed route.
- [x] CH8 Certify the guard table ordering and updates. [Both terminal hypotheses](archive/Uniform2754ChainGuard.md) are available for the specified terminal tables.
- [x] CH9 Independent enumeration matched 950,576 masked thresholds, 12,096 bins and 915 small rows.
- [x] CH9 Independent full audit matched 116,233 fields across 358 matrices. Reproduction.
- [x] CH10 [Batch terminal contractions and prove equality](../src/Uniform2754ChainTerminal.lean) with the full role calculation, checked against all imports.
- [x] Connect both kinds of inputs in [the common row theorem](../src/Uniform2754SmallCohort.lean). All six prepared directories passed.
- [x] [Join the two page conditions into Certified](../src/Uniform2754SmallPanelSweep.lean). The proof uses 567 pages and the previously checked load 1.
- [x] Verify prices on all 567 pages. [All loads joined](../src/Uniform2754SmallPanelComplete.lean). See the [live count by load](archive/Uniform2754PageProgress.md).
- [x] CH11 [Successor support](../src/Uniform2754ChainSupportAll.lean) verified across all 567 pages on the full project.
- [x] [Combined theorem](../src/Uniform2754SmallPanelActive.lean) incorporates all support, loads 1 through 8 and 28. [checkedFits](../src/Uniform2754SmallPanelChecked.lean) now supplies both marked shapes and takes a single predicate for loads 9 through 27 plus the screened costs.
- [x] [Two named helpers excluded for nine steps](../src/Uniform2754SmallPinConflict.lean). A third helping immediately excludes it from all eight later tests. Pricing this result on physical histories remains open.
- [x] [Assign direct tests uniquely](../src/Uniform2754SmallPinAssignment.lean), including rank constraints on repeated use. [Nine-step exception](../src/Uniform2754SmallPinService.lean) requires a rank win and an extreme position. [Repeated repair markers](../src/Uniform2754SmallPinGap.lean) at separation nine require a left endpoint.
- [ ] Bound joint costs with these constraints, including forced arrivals and late tests. Conditional projections do not count toward the final total.
- [x] Prove the physical prefix coverage and width grouping in ChainRepairPaid and ChainRepairReturn.
- [ ] Derive and sum the physical prefix costs.
- [x] [Reduce active physical rows to integer checks](archive/Uniform2754ChainActive.md). Each matrix entry is below 2^256.
- [ ] Assemble local counts including exceptional start and last blocks. Reconcile shared targets, direction, marks, rank costs, and the empty split.
- [ ] Verify all reachable rows or a covering superset, including scalar tails, with no conditional row assumption.
- [ ] Aggregate loads 1–28 and widths 16, 32, 64 using exact weights. Check both totals and replace the direct comparison.
- [ ] Trace every new theorem into final imports and retire displaced dependencies only after matching their conclusions.

### Joint price checks

- [x] Route direct and retained duties through the same bucket pricing interface in SmallDueBridge.pricedBill.
- [x] Reduce both kinds of price to numerical cell tests in SmallDueCells.cellBill.
- [x] Prove the separate initial price using the full nominal span in SmallPinRoot.rootAware. SmallPinWaiver.priced supplies all nonright rates, including the unique possible initial donation.
- [x] Check the integer denominator and the subset threshold inequality in SmallPinFormula and SmallPinCap. SmallPinCapAudit.py compared 1,418,004 rounded cases. The upper estimate was equal in 1,416,420 and lower in the rest.
- [x] Bound distinct simultaneous step 10 and 11 charges with variable prices in SmallPinTariff.paidRecords.
- [ ] Supply arithmetic receipts, duty prices and the remaining outside price.
- [x] Bound a named earlier offer with the actual schedule in SmallPinNamed.rateFor when t+c ≥ j+2.
- [x] Reduce step 10 to a single 16-cell allowance or one shallow marker in SmallPinTrim.reduceTen.
- [x] Prove uniqueness of the charged repair per later event and label in SmallPinConsecutive.singleBill.
- [x] Evaluate repeated slot demands using descending factorials in SmallPinMixed.mixed.
- [ ] Connect joint counts to the full weighted sum, including the initial pin exception and the right edge.

### Integration and alternate late calculation

- [x] PackedRow.validated establishes the direct comparison for the specified guide. SmallDueCandidate.candidateBill connects it to the shared price. Numeric evaluation and duty receipts remain.
- [x] SmallPinLedger.toBook connects the actual physical rates to Length.Book conditional on aggregate prices.
- [x] SmallPinTwo.withoutDuplicates restricts a repeated charge to two cells.
- [x] SmallEdgeActual.combinedPrice proves the guard comparison after independently refreshing two groups of helper suffixes, conditional on retaining the projected history.
- [ ] Apply this comparison to the actual shape cases and evaluate them. SmallEdgeForecast.py projects 80.94 μG saved. The alternative archive prices overlap and are excluded.
- [ ] Certify aggregate values and reconcile any shift in the duty assumption and the remaining joint calculation.

## Remaining work beyond this calculation

*(2,753 fallback line; figures from 16 December or earlier; see docs/CHECKLIST.md 2.1 for current)* Dependency audit tracks the wider submission. Recheck which A–D cost obligations remain after integration. Supply both actual prices, including any surviving late and outside cases. Close E retained execution and boundary comparison, F service and signing interfaces, G execution evidence and H packaging. Rebuild from a clean checkout, record peak RSS, measure source closure against 32 MiB, schedule with two threads under memory limits, verify within ten hours and check final assumptions. The old closure was 131.95 MiB with a simulated 19.88 hours. Those figures do not measure this route (checklist: about 528 MiB, docs/CHECKLIST.md 4.1; about 35.5 h against 20 thread-hours, docs/CHECKLIST.md 4.2). Stages A to H and the dependency audit are this sheet's; the checklist does not use them.

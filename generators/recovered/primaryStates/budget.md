| D1 scenario | D1 raw | Room raw | Room scaled |
|---|---:|---:|---:|
| Central | 2,190.30500 | 421.163943 | 460.838807 |
| Short lag | 2,439.28200 | 172.186943 | 188.407452 |
| Individual ceiling | 2,732.58277 | -121.113827 | -132.523101 |

Largest D1 that fits at these prices is 2,611.468943.

Outside 2755.595 gives central room 166.630317 and short-lag room -82.346683 raw.

Outside 2850.495 gives central room 71.730317 and short-lag room -177.246683 raw.

| Latest D1 | Retained | Maximum outside |
|---:|---:|---:|
| 2,184.5416383 | 1,141.802574 | 2,911.4955162 |

| Outside scenario | Outside raw | Central room | Scalable D1 room | Short-lag room |
|---|---:|---:|---:|---:|
| Earlier spans only | 2,684.781261 | 226.714255 | 225.446009 | -28.026106 |
| Eight possible helpers | 2,914.458794 | -2.963278 | -4.231524 | -257.703640 |
| Separate four and eight | 2,819.321898 | 92.173618 | 90.905372 | -162.566744 |
| Minimal witnesses | 2,685.966771 | 225.528745 | 224.260499 | -29.211616 |
| Later visits at step 11 only | 2,708.386694 | 203.108822 | 201.840576 | -51.631540 |
| Step 11 with markers | 2,775.683581 | 135.811935 | 134.543689 | -118.928426 |
| Both steps, uniform premium and 16 cells | 3,091.263481 | -179.767965 | -181.036211 | -434.508326 |
| Active intervals, all 25 loads | 2,884.259621 | 27.235895 | 25.967649 | -227.504466 |
| Active intervals with singleton adjustment | 2,849.058514 | 62.437002 | 61.168756 | -192.303360 |
| Also applying the nearby helper bound | 2,768.118259 | 143.377257 | 142.109011 | -111.363104 |

## Combined forecast

### Current mathematical forecast

**Conditional mathematical forecast.** Positive room means the model fits. The calculations are still being checked against the actual construction. None is an end-to-end Lean result.

The [whole three-role calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWholeThree.md) covers all 2,025 cells. It keeps 375 prior direct prices, replaces 1,500 ordinary prices and proves 150 cells empty on paper. The new branch pays 1,870.230648 μG including 62.978091 μG old reserves, 2 μG for extra pruning and upward rounding of the 1,500 prices. This saves 124.424155 μG. Physical transfer and arithmetic certification are still required.

The [high-load late replay](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagHigh.md) uses 18.018 μG across 942 rows. Replacing the archived remainder costs +6.071 μG. The alternative 7.255 μG estimate is excluded pending its additional comparison.

The [physical interior invoice](hybrid-work/leader/record2756/trade2755/Uniform2754ChainMixedFixCoverage.md) uses actualSplit and outsideSigned directly. It removes the 14.910061 μG sensitivity for a superseded calculation. No ordered rebate is claimed.

The [step 36 estimate](hybrid-work/leader/record2756/trade2755/Uniform2754ChainOrderedProofShortcut.py) adds 3.051477 μG after reserve and rounding. The [fallback sweep](hybrid-work/leader/record2756/trade2755/Uniform2754ChainPrefixProofSweep.csv) adds another 2.452975 μG at threshold 100 across all 936 rows. Both remain estimates.

**Warm update.** The verified prices for loads [3](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofQ3.lean), [4](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofFourPrice.lean), [5](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofFiveTightPrice.lean), [6](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofSixPrice.lean), [7](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofSevenPackedPrice.lean) total 5.024233002 μG. The [cap-nine estimate](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofTraceLiveAll.csv) supplies the other 21 loads, updated where the [screened model](hybrid-work/leader/record2756/trade2755/Uniform2754ChainWarmProofTraceLagScreenPolicy.csv) is available. The combined cost rounds up to 956.138 μG. The change from the workbook plan of 920.097 μG is +36.041 μG.

**Terminal update.** All 26 loads have [grouped prices](hybrid-work/leader/record2756/trade2755/Uniform2754ChainDueGroupResults.csv). The upward-rounded 117.578906 μG replaces 114.232326 μG once. It includes 116.772560 retained, 0.806031 [overflow](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerDueTail.md) and 0.000314 pruning. The separate 0.123 μG remains counted once. This costs +3.346580 μG. The [prior mixed-price issues](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagFiveAudit.md) are bypassed here.

**Current stop scenario** uses 1,011.982 μG for higher loads and 4,641.715 μG for lower loads, leaving **+584.143 μG** of the 6,237.840 μG pool. The [combined ledger](hybrid-work/leader/record2756/trade2755/Uniform2754ChainDetailedLedger.lean) also requires the higher charge to fit 2,732.583 μG. Its separate margin is 1,720.601 μG. Both conditions fit numerically.

| Load | Current charge | Projected cost, μG |
|---|---|---:|
| D1 | Early complete and last endpoints | 499.094592 |
| D1 | Early gaps | 482.148838 |
| D1 | Late loads | 18.018398 |
| D1 | Omissions, pruning and cushions | 12.719793 |
| D2 | Three roles | 1,870.230648 |
| D2 | Complete sizes from four | 376.549257 |
| D2 | Incomplete | 482.000000 |
| D2 | Warm | 956.138000 |
| D2 | Terminal including overflow and pruning | 117.578906 |
| D2 | Retained fixed | 0.123000 |
| D2 | Late | 829.896244 |
| D2 | Layer zero | 9.199000 |
| | **Total** | **5,653.696677** |
| | **Remaining** | **+584.143052** |

The [direct late replay](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagLate.md) replaces 910.307 μG once with 829.896 μG across all 936 rows. It retains 9.199 μG for layer zero. This adds +80.411 μG to each scenario below. Charging the full late continuation instead costs 1,009.976 μG and leaves +404.063 μG in the first scenario. All figures are conditional on the numerical and physical comparisons.

| Early scenario | Ordinary, μG | Complete, μG | Incomplete, μG | Room with late stop, μG | Room with full late cost, μG |
|---|---:|---:|---:|---:|---:|
| Pair · All direct | 1,870.231 | 580.337 | 482 | +345.757 | +165.677 |
| Pair · Higher incomplete allowance | 1,870.231 | 580.337 | 526 | +301.757 | +121.677 |
| Pair · Earlier ordered limit of eight | 1,870.231 | 700.729 | 482 | +225.365 | +45.285 |
| Pair · Individual prefix ceilings | 1,870.231 | 580.337 | 354 | +473.757 | +293.677 |
| Stop · All direct | 1,870.231 | 376.549 | 482 | +584.143 | +404.063 |
| Stop · Higher incomplete allowance | 1,870.231 | 376.549 | 526 | +540.143 | +360.063 |
| Stop · Earlier ordered limit of eight | 1,870.231 | 543.204 | 482 | +417.488 | +237.408 |
| Stop · Individual prefix ceilings | 1,870.231 | 376.549 | 354 | +712.143 | +532.063 |

Each row is an alternative. Positive margins depend on the [carrier argument](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalCarrier.md), the incomplete suffix, physical transfer and numerical certification. The alternative incomplete allowances cover different prefix estimates and do not bound all remaining risk.

#### Previous comparison using the older ordinary estimate

All rows pay 2,154.278 μG for [ordinary cases](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerSimpleB.md), including both reserves and no signed deductions. They replace the old provisional residual in full. The [incomplete cases](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagGapScale.csv) receive 423 μG, rounding up the older estimate times 1.5 and the endpoint correction. The [complete cases](hybrid-work/leader/record2756/trade2755/Uniform2754ChainResidualSummary.md) include 0.040 μG for dropped terms. Lower costs and higher room are better.

| Carrier treatment | Available for residuals, μG | Complete cost, μG | Incomplete reserve, μG | Room left, μG |
|---|---:|---:|---:|---:|
| Plain, early ordered through 8 | 780.527 | 1,048.335 | 423.000 | -690.807 |
| Plain, early ordered through 10 | 780.527 | 956.191 | 423.000 | -598.663 |
| One direction paired, early ordered through 8 | 1,074.192 | 700.729 | 423.000 | -49.537 |
| One direction paired, early ordered through 10 | 1,074.192 | 580.337 | 423.000 | +70.855 |
| Stop at first departure, early ordered through 8 | 1,108.790 | 543.204 | 423.000 | +142.586 |
| Stop at first departure, early ordered through 10 | 1,108.790 | 376.549 | 423.000 | +309.241 |

Each row is a separate scenario. The [carrier arguments](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalCarrier.md) require that the later target directions remain free in the enlarged calculation. The incomplete reserve depends on transferring the archived suffix comparison. The ordinary mixed term still uses a forecast. No further savings on three-marker cases have been counted.

#### Earlier comparison including a provisional residual

**Partial forecast only.** Positive values are room left for the remaining work. The unresolved charge is the combined cost across loads 4–28 of later interactions with the selected markers, above the provisional residual already included. Neither column asserts that the remaining charges will fit.

The [late trial](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalEndReview.csv) replaces only columns 27–36 and late extra in the high-load ledger. Including [reserves](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalEndDebit.csv), it costs 17.630 instead of 683.376 μG. The other rows, gap charges and existing late stress reserve are unchanged. The right column includes the resulting 665.747 μG saving once.

| Ordinary scenario | Ordinary cost, μG | Room before late change, μG | Room with late change, μG |
|---|---:|---:|---:|
| No deductions | 2,152.440 | -176.988 | +488.758 |
| Primary deductions | 1,901.445 | +74.007 | +739.753 |
| Including secondary deductions | 1,700.513 | +274.939 | +940.685 |

The [ordinary calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerForecastA.md) includes 125.905 μG estimated mixed increase using four loads. Its sensitivity range is 100.490–148.237 μG. These projections replace the ordinary charge in the common suffix comparison below. They are independent of the additional marker costs still under review. The early calculation uses the largest-excess version. The provisional residual is 293.607 μG.

### Previous comparisons

**Under mathematical review.** See the [current forecast](#current-mathematical-forecast) for the newest calculation. The [joint stress test](#joint-stress-test-before-revised-credits) removes inherited credits and varies the early argument. The historical projection below assumes the selected credits remain available.

**Reference projection is 501.318 μG.** Positive room means the projected charges fit. This uses the smaller schedule, the 14 selected groups and all 25 [rounded load targets](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagTargets.csv). The end-to-end proof is open.

Using [16-bit endpoint caps](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairCompactRows.csv) would spend 3.638671 μG of that room, leaving **497.679 μG**. This includes all 129 rows and assumes no savings from the ordered history trial.

The [pool inequality](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagLoad.lean) allows 3,523.587584 μG for D1 and retained charges together if the load targets and the late edge hold. That is their combined spending limit. The projected room above is what remains after estimated spending.

The ordered history trial could add 456.071 μG, bringing projected room to 957.389 μG. Neither forecast includes the optional late saving or the additional load 28 tariff trial. [Compare grids](#finer-grid-trial).

### Mathematical risk and break-even cost

The figures below describe the compact schedule only. They are conditional estimates. No allowance has been made for unresolved changes to the window prices. The history calculation already requires ordered continuation. Only the improvement from a different ordering calculation is optional.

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

The selected ordinary cost of 1,521.687 μG already deducts about 452.998 μG from the earlier gross cost. The stress test removes that entire line and the old 273.059 μG residual. It inserts the [revised gross ordinary](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerAccounting.csv) of 1,958.003 μG and [revised residual](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagSpectrum.csv) of 413.695 μG once each. It also charges 5.175 μG for omitted early rows and [6.942 μG for the late cap](hybrid-work/leader/record2756/trade2755/Uniform2754ChainLateReview.md).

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

A separate [25-load replay](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerBill.csv) preserves the old prices outside the prior-only branch so its gross is **1,976.827 μG**. Replacing the gross and deductions together avoids applying credits to incompatible prices. The table keeps the same 413.695 μG residual and the extra 14.910 μG sensitivity from above.

| Ordinary comparison | Cost, μG | Room with padded full direction, μG | Room with ordering through eight, μG |
|---|---:|---:|---:|
| Gross before deductions | 1,976.827 | +42.274 | -180.903 |
| After prior-only credit | 1,935.347 | +83.755 | -139.423 |
| Also active cases | 1,851.801 | +167.300 | -55.878 |
| Also single cases | 1,734.678 | +284.423 | +61.245 |

Positive room here is the amount available for **all** unresolved changes together, including the mixed surcharge. Each deduction is conditional on the [accounting hypotheses](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowLedgerAccounting.md). No other inherited deduction is used. The two columns differ in early history assumptions, and neither is a proved margin.

### Simpler route under review

This comparison replaces three entire charges in the compact forecast. The [simpler early calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalPrefix.md) costs 850.126 μG with ordered terms through size eight and load 53. It grants the remaining partial word, pads the population and pays the full direction cost. It needs no inner-quarter or reflection argument. This test also reserves 3.897556 μG for [overflow and omitted prefix mass](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalPositive.md), 6.942 μG for the late cap and 14.910 μG of post sensitivity.

The [new residual](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagRightSum.csv) includes the reverse waiver, preferred departures and [summed slot premiums](hybrid-work/leader/record2756/trade2755/Uniform2754ChainInsertionReview.md). It costs 298.343 μG with the coupled target average or 731.182 μG with a maximum over target prefixes. Each includes mixed residuals once.

| Ordinary deductions allowed | Ordinary μG | Room using target average, μG | Room using target maximum, μG |
|---|---:|---:|---:|
| None | 1,976.827 | -44.683 | -477.522 |
| Prior only | 1,935.347 | -3.203 | -436.042 |
| Prior and active | 1,851.801 | +80.343 | -352.496 |
| Prior, active and single | 1,734.678 | +197.466 | -235.374 |

The last two columns are alternatives. The room shown must still absorb the mixed surcharge and any further repair exposures. The [earlier-pair analysis](hybrid-work/leader/record2756/trade2755/Uniform2754ChainPrefixReview.md) covers positive witnesses before terminal conditioning. The [terminal calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainTerminalReview.md) prices endpoint increments given coefficient bounds. The missing step is a single physical argument connecting these estimates, including first use after the [right endpoint split](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRightReview.md). The split is included. The maximum is a stress test. The average uses the exterior uniform ticket law and needs pointwise bounds before averaging. Do not add these changes to the earlier sensitivity rows.

### Common suffix scenarios

**Partial forecast.** These figures precede the [later repair costs](hybrid-work/leader/record2756/trade2755/Uniform2754ChainPostEnvelope.md) and the outstanding mixed corrections. The fixed-position trial alone exceeds the entire margin at load 20. The grouped method is under review. No end-to-end surplus has been established.

Each row uses the same [summed-slot residual with the convexity bound](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagContact.md) of 293.607 μG including the provisional mixed charge. The [common suffix with the existing terminal formula](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalBulkTable.md) replaces the full early price including 3.924 μG for omissions and overflow. All other charges match the simpler route. Positive room must still pay for any increases in mixed or later repairs. The rightmost column includes only the three primary deductions.

| Marked roles | Early cost incl. exceptions, μG | Room without deductions, μG | Room with deductions, μG |
|---|---:|---:|---:|
| Largest excess | 815.451 | -1.375 | +240.773 |
| Three bins | 864.807 | -50.731 | +191.418 |
| First free | 888.666 | -74.590 | +167.558 |
| Two bins | 981.611 | -167.535 | +74.614 |

### Baselines before load adjustments

The 85-choice baseline leaves 519.445054 μG before the load adjustments. The table below reconciles that baseline with the selected calculation.

The [smaller calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairFold.md) leaves **330.259266 μG** if used instead. It spends 189.185788 μG to reduce the estimated number of recurrence updates by about 20× versus the prior rounded grid. Lean checks the recurrence rule and sum of 129 inputs. Pricing the individual inputs and meeting the resource limits are open for both alternatives.

The [ordered history trial](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairPhysicalAudit.md) would add **456.071177 μG** to the smaller plan by lowering the early complete charge. The partial, endpoint and pruning amounts stay fixed. Lean now checks the reverse selection rule and the rolling count changes. The trial still needs a bound on the total weight of the selected histories and their opening prices. It is excluded from the forecasts above.

| Component | Cost in raw μG | Room remaining |
|---|---:|---:|
| Starting budget | | 6,237.839728 |
| History with 85 long menu choices | 1,798.639720 | 4,439.200009 |
| Direct with joint refinement | 920.089083 | 3,519.110926 |
| Terminal split | 114.232326 | 3,404.878600 |
| Truncation estimate | 0.123000 | 3,404.755600 |
| Outside with earlier histories | 2,885.310546 | 519.445054 |
| **Current total** | **5,718.394675** | **519.445054** |

The [restored history replay](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierRestored.csv) adds 0.187547 μG to the all-lengths cost. The [narrower windows](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierNarrow.csv) reduce that revised cost by 115.226217 μG. This takes room from 349.984929 to 465.211146 μG. The [85-choice replay](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierTrim.csv) gains another 54.233908 μG net. It spends 0.275280 μG on 70 rows and saves 54.509188 μG on the others. The conditional late saving of 80.940255 μG would raise room to 600.385308 μG. The partial later-return pilot is excluded from both figures.

Two allowance checks span all 25 loads. Requiring an actual miss saves an estimated 54.005184 to 58.105210 μG on [terms with no middle or later charge](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagPrior.csv) and 32.364950 to 34.464692 μG on [terms with exactly one charge](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagSoloGrant.csv). Applying only the lower estimates would leave 416.629400 μG on the smaller schedule. Both are conditional and excluded from the headline forecasts.

### Later-return pilot

Positive change consumes room. Negative change restores it. Each column compares with the same earlier estimate, so the columns must never be added together. These rows remain separate from the overall forecast.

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

The [pilot](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagCombined.csv) charges the full cost for unsupported later terminal cases and keeps the previous middle prices above the tested cutoff. No savings for pairs or mixed histories are included. The final column includes the age-10 correction for single later misses. Totals across all loads require further work.

### Combined measurements on completed loads

The [combined calculation](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagTotals.csv) covers 25 loads. This replaces the preceding pilot for those loads and already includes their share of the prefix estimate. Missing measurements retain their previous prices.

Load 28 has the largest overrun at 69.706 μG above its reference. That loss is already included below. Only measured mixed cases receive savings.

| Change | Room gained in μG |
|---|---:|
| Later returns including age 10 | -51.466 |
| Mixed cases on 25 loads | +33.628 |
| Prefix with no middle or later charge | +54.005 |
| Single middle or later charge on 25 loads | +32.365 |
| **Net change** | **+68.532** |

Applying this subtotal alone would leave **398.791 μG** with the smaller plan or **587.977 μG** with the 85-choice plan. Both estimates remain conditional. The [calculation notes](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLag.md) explain the disjoint terms.

If the ordered history trial is justified as well, the smaller plan would have 854.862 μG remaining. This includes the 456.071 μG improvement exactly once. It excludes the optional late saving.

### Finer grid trial

Each row uses the smaller schedule. Positive room is favorable. The rightmost column also assumes the ordered history argument succeeds. These are alternative forecasts.

| Grid | States | Room in μG | With ordered histories |
|---|---:|---:|---:|
| Original | 293,076 | 398.791 | 854.862 |
| Selected early groups | 398,125 | 501.318 | 957.389 |
| All groups | 882,717 | 523.356 | 979.428 |

The [selected alternative](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimPostLagPlans.csv) switches 14 early groups to stride 8. It recovers 102.526 μG relative to the original grid. Lean checks the grid rule and the individual price certificates. Applying the prices to all physical histories remains open.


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

Room in raw μG, higher is better. Each row replaces the entire direct term. The right column adds the cut 40 projection once. No late group saving is assumed in the first two columns of figures.

| Direct calculation | Direct cost | Room excluding late saving | With late saving | With late saving and cut 40 |
|---|---:|---:|---:|---:|
| Earlier baseline | 1,084.376004 | -114.547805 | -33.607551 | 31.334426 |
| Sharper return delay | 928.522173 | 41.306026 | 122.246280 | 187.188257 |
| Sharper delay and remove consumed labels | 920.089083 | 49.739116 | 130.679370 | 195.621347 |

The [26-load comparison](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRimWarm.csv) keeps the original rate for the last release and fallback cases. The sharper delay and the removal of consumed labels overlap. Their joint price is measured directly. The table leaves the separate duty calculation unchanged.

The independent [terminal split](hybrid-work/leader/record2756/trade2755/Uniform2754SmallDueSplit.csv) reduces the duty estimate from 131.381937 to 114.232326 across 26 loads. Adding its 17.149611 saving to the last row projects 66.888727 raw μG without the late or cut 40 savings. The local identity passed in [Lean](hybrid-work/leader/record2756/trade2755/Uniform2754SmallDueSplit.lean). The state transitions, cutoff residuals and total still need verification.

### How much additional cost could the calculation absorb?

Each row assumes the joint direct refinement and the separate terminal split. The middle column holds back the late and cut 40 savings. Positive room is the total allowance for all unresolved costs together.

| Outside calculation | Room before late and cut 40 | Room including both |
|---|---:|---:|
| Earlier outside estimate | 66.888727 | 212.770958 |
| New nine-step estimate before correcting surrounding histories | 141.271246 | 287.153477 |
| With earlier histories across all 25 loads | 132.153223 | 278.035454 |

The [25-load comparison](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowNamedCollect.json) projects an additional 74.382519 raw μG. It already includes the first-choice improvement. The [earlier histories](hybrid-work/leader/record2756/trade2755/Uniform2754ChainCompactWindowPrefixCollect.json) use 9.118023 of that gain, leaving 65.264496 over the earlier outside estimate. The last row retains the old assumptions about later returns. No row is certified.

### Replaying the strict earlier-gap rule

The proved split allows ties on the later side only. These runs replace the entire D1 estimate, including cut 40. Each line also includes the joint direct estimate, terminal split and earlier histories. Unresolved later returns still have to fit in the room shown.

| D1 replay | D1 cost | Room without late saving | Room with late saving |
|---|---:|---:|---:|
| [Matched histories](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierPublish.csv) | 2,120.049054 | 198.035720 | 278.975974 |
| [Strict earlier gaps on short rows](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierShort.csv) | 2,116.201930 | 201.882844 | 282.823098 |
| [Also on middle rows](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierMid.csv) | 2,047.186485 | 270.898288 | 351.838543 |
| [All lengths](hybrid-work/leader/record2756/trade2755/Uniform2754ChainRepairEarlierAll.csv) | 1,967.912298 | 350.172475 | 431.112730 |

Each replay sums 129 width and load rows. The integer conversion follows Uniform2754HighSourceOrbitFirstSimple.py. The row prices themselves are numerical projections.


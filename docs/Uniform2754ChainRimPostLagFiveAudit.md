# What FiveFullD still assumes

FiveFullD prices **1994.654803 μG**. The high-priority issue is the early post price used on retained cells. The transfer applies the same age-based tariff on many physically different histories. I found no discrepancy between any of the 25 frozen lag-15 price files and the code that sets those prices. Their values are a stress test. They are not pointwise consequences of the available local upper estimates.

## Ranked risks

1. **Mixed, one or more earlier paid middle tests plus an early post test.** The 527.063256 retained mixed total also includes middle-only cases, so it is not a measure of this subset. [Profile.profile](Uniform2754ChainCompactWindowProfile.py) starts from isolated K=2, rounds base and activation increment separately, then multiplies them by 2.8 and 1.4. At t<36 [Middle.coupled](Uniform2754ChainRimPostMiddle.py) uses exactly this pair independent of the earlier debt list. In contrast [Post.ready](Uniform2754ChainRimPostConnect.lean) asks for a price at the actual multAt and extra fees for every supported later mark list. The fee uplift for unassigned departures in LedgerLifted is a separate correction and cannot on its own discharge that hypothesis. An individual comparison fails even for one earlier test and K=2. At q=20, E mode, earlier f=4, age 13 and K=2 the early local affine calculation gives base 7.348863, activated total 62.023428. The scheduled pair in the same units is 4.421875, 32.296875. The mismatch persists on some rows of LongCases with the longer geometric exclusion.
2. **Late part of the same early-price range.** When t=29…35 the terminal support and selected terminal labels matter. The early price still comes from t≤28 and ignores those labels. Example q=20, j=22, t=35, E mode, f=4, K=0, one selected helper gives 4.560452, 76.719762 at the same scheduled price as above. This is an unreplaced j. The later tail at t≥36 has separate repricing. The j=22 direct alternative below removes this example.
3. **Large booked counts even without middle debt.** The separate nonmixed calculation in [LedgerLater](Uniform2754ChainCompactWindowLedgerLater.py) loads the same early menu. In the isolated Pilot comparisons all 300 rows for K=0…3 fit. K=4 exceeds the menu in 25/75 rows and K≥5 in 370/387. A tighter proof using a weighted count distribution, or a distinct charge for highly occupied histories, is needed if using this family of bounds. Similar exposure can arise from adjacent post tests even with small K. The lag multipliers 1.2 at 11 and 1.1 at 10 and 12…15 assume a local comparison that still needs proof. The spacing and marker-order lemmas do not imply it.
4. **Physical transfer under signed evaluation.** The excess charge assumes a departing owner is used first and each unassigned departure pays at most once. Apply this to the positive physical scan, erase the chosen owner, then prove the signed expansion evaluates its upper tariff. The [existing exposure argument](Uniform2754ChainCompactWindowLedgerMixed.md) is conditional on that transfer. Retain the synthetic, dormant and degree reserves in full. The first-slot restoration corrects a separate signed constant. The selected terminal bin 3+ uses k=8 in Range.prices, so I found no three-owner truncation there. The omitted 43 is paid through Account.skip, not a second missing test.

These are comparisons between upper models. A failed comparison does **not** establish a physical counterexample. Some extreme screen rows need not be reachable and some have a much looser envelope than the best local argument. The magnitude of a local excess cannot be multiplied by the full mixed total to estimate a global debit.

## Local price screens

[Comparison table](Uniform2754ChainRimPostLagFiveAudit.csv) counts parameter rows, not weighted frequencies. All quoted local prices are in units of 1/1024. Compare both base b and the total b+g for one activation. K counts booked labels in t+10…min(t+15,43). For early AffineCases the row key is mode, first, last, age, K. Terminal adds t before K and m afterwards. The three-plus category overprices the intervening range. Quick screens and longer geometric alternatives have different caps and sampling. Do not add them.

| q20 screen | One earlier | Two earlier | Three or more |
|---|---:|---:|---:|
| Early, above either price | 87 / 324 | 534 / 1656 | 1013 / 1344 |
| Terminal, above either price | 451 / 2068 | 2605 / 10896 | 5722 / 8892 |

## Smaller exposed set under existing direct formulas

On any fixed (width, q, j) select either the complete ordinary transfer or the whole direct stop charge for m=3. The latter removes mixed and nonmixed together, never a signed piece. Keep all original reserves, and all m≥4 and incomplete charges. [Exposure](Uniform2754ChainRimPostLagFiveExposure.csv) reports unrounded differences on the 1500 remaining candidates j≥3. A negative delta saves room. Rows j=1,2 have zero price at all eligible widths under the existing routing. The selection rule may depend on stored numerical prices only, before seeing any physical history.

| Additional direct choice | Extra rows | Mixed exposure removed, μG | Total change, μG |
|---|---:|---:|---:|
| j=15 | 75 | 39.341924 | −14.963138 |
| j=15,21,22 | 225 | 84.477196 | −11.157219 |
| Every cheaper direct cell | 431 | 61.722598 | −40.596436 |
| Direct cheaper than nonmixed + twice mixed | 545 | 143.108797 | −3.127204 |

The three extra fixed dates give 1983.497584 μG and leave 442.586059 μG mixed. They use the same lags 0,2,1 and coefficient types as the five original sites. [Extra](Uniform2754ChainRimPostLagFiveExtra.csv) reruns the exact dyadic formula on the 225 additional price rows. The greatest difference from ThreeGain.stop is below 3.56·10⁻¹⁵ μG. Rounding upward separately to 10⁻¹² gives 270.513127343428 μG in total. The exact check establishes the contraction of the stored inputs only. The alternate per-cell selections have not had this independent check. These options are not cumulative.

## Reproduction

From trade2755 with the original scratch inputs in /tmp, run the following in a fresh directory for outputs.

    X=$(mktemp -d)
    python3 -B Uniform2754ChainRimPostLagFiveAudit.py "$X/check.csv" "$X/exposure.csv"
    python3 -B Uniform2754ChainRimPostLagFiveExtra.py /tmp/LedgerThree-complete "$X/extra.csv" {4..28}

The first script reads lag15 JSONs and the existing Pilot, Tail, AffineCases, AffineTerminal, LongCases, AffineQuickCases and AffineQuickTerminal screens. The second reads the same source files as [FiveDyadic](Uniform2754ChainCompactWindowLedgerFiveDyadic.py). Neither modifies shared inputs or launches a new physical schedule replay.

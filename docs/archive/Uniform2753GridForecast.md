# Shared tables for the two late terms

The 66-cell replay uses loads 7 through 28 at widths 16, 32 and 64. The estimates below use one common table across degrees for each cell and date at dates 32 and 33. Dates 34 through 39 retain the archived separate prices. Lower cost is better. All numbers are μG.

| Degree calculation | Combined use | Room inside 170.805449 |
|---|---:|---:|
| Separate calculation per degree | 56.515937 | 114.289511 |
| One table using uniform weights | 91.018323 | 79.787125 |
| One table scaled with resolution 65,536 | 63.862036 | 106.943412 |
| One table scaled with resolution 256 | 63.868334 | 106.937115 |

The scaled calculation costs 7.346099 more than separate degree calculations. The coarser resolution costs another 0.006298. Both keep the same number of tables. The residual allowance is already included in the overall forecast, so none of this room is added to the main balance.

## Reproduce

From the directory containing this file, run

```sh
python3 -BS Uniform2753GridSharing.py Uniform2753GridData.zip
c++ -O3 -std=c++17 Uniform2754ChainPrefixProofOpenScalar.cpp -o /tmp/uniform2753-side
python3 -BS Uniform2753GridForecast.py /tmp/uniform2753-side
```

The grid archive contains raw profiles and unpruned prefixes. Both checks compare each prefix byte for byte with Uniform2753OpenData.zip and compare every weighted moment to relative tolerance 1e-9. The profile masses and side calculation use floating point. The forecast omits any extra cost of compressing the prefix states or rounding intermediate pages. Only the terminal integer rounding is included.

For degree d, the scaled factor is the ceiling of resolution times 134^d divided by the relative scaled moment to power 0.8, with the relative moment floored at 1e-14. The factor is a free positive integer in the proof. A single upper price is the maximum over degrees of each integer numerator multiplied by twice its factor and divided by 2048^d, rounded upward. The final bounds divide the shared price by each individual factor.

## Checked scope

The integer recurrence, upward rounding, monotonicity, maximum across degrees and three concrete evaluations passed Lean. The examples in Uniform2753IntegerPilot use uniform factors and include two at load 28. Uniform2753CoverPacket proves the grouped rate bounds for dates 32 through 39. The full numerical prefix checks, side costs and aggregate inequality remain open. A passing replay is insufficient to mark any of those prices verified.

## Compressed replay and verification status

Run `python3 -BS Uniform2753ReplayArchive.py` to validate the archived factors and reproduce rows 529–540 of the workbook. The archive stores integer outputs and factor lists. This reproduces downstream arithmetic without regenerating the large input decks. The compressed prefix calculations themselves require independent Lean verification.

The two-date run costs 51.946584 μG. It excludes dates 34 through 39. The joint run with the original padding of 12 costs 93.523843 μG for all eight dates, including 4.082115 μG in projections. This leaves 77.281606 μG of the internal 170.805449 μG allowance. Lower cost is better. These runs are alternatives. Their totals must never be added together.

The previous profile assigned one premium whenever the active count was positive. The current calculation reads the event from the rate table. To isolate that change, the coarse run uses identical compression, factors and rounding with only the premium selector changed. At width 16 the date 33 reductions at loads 7, 14 and 28 are 7.15%, 24.25% and 65.15%. This explains part of the change from the archived forecast. It does not establish equivalence of every entry with Lean.

The eight-date Lean path uses padding 8 and omits the four unused dates. Uniform2753EightDocket proves the sum comparison. Uniform2753EightBill connects verified caches to the required inputs. Uniform2753EightCompact proves that the smaller rate formulas give the same terminal sheet. The concrete tables and complete sum remain open. The direct load-7 evaluator and its compact variant both reached the 15 GiB guard.

To regenerate a cell with prepared partial, rates28b0 through rates28b5, factor files and state menus, compile Uniform2753JointReplay.cpp with C++17, GMP and GMPXX. Run with ROOT 28 MENU, optionally preceded by --pair, --coarse-flag or --legacy-pad. The default uses padding 8. Each menu must contain one load and width. The archive stores the resulting totals, not the large decks or state menus.

## Sharing across widths

The full padding-8 replay also uses 93.523843 μG. Using the same degree weights for all three widths gives 93.507672 μG, leaving 77.297776 μG inside the late allowance. In this comparison each width retains its own state cutoffs. The last row of the workbook goes one step further by using the width-16 checkpoint for blocks 5 through 9. That experiment requires the union of all requested pooled keys at block 5. Run with `--shared` and supply each load's width-16 menu before its width-32 and width-64 menus. The checker rejects different factors within a group. A partial row has no reported room.

Lean checked the sparse evaluator against four C++ outputs for load 7 at width 16, covering a detailed entry and a pooled entry at each of dates 32 and 33. It also checked the general cross-width equality, checkpoint splitting, shared input theorem and conditional shared limit. These results leave the actual cached arithmetic to certify. The numerical replays and spot checks cannot substitute for the full set of receipts.

The final shared checkpoint run finished all 66 cells, costing **93.022749 μG** and leaving **77.782700 μG** internally. Sharing the block-5 cutoff policy improves the price by 0.484923 μG compared with common factors alone. Both runs use the same factors. At width 16 the outputs agree byte for byte. At widths 32 and 64 the final run uses the width-16 cutoff decisions starting with block 5. Every requested block-5 key was included in the reference menu for the corresponding load.

The four sparse samples also passed as indexed pieces via Uniform2753SampleIndex. Lean proves each resulting lookup valid for every width. The remaining cost is generating and certifying the other lookups and assembling all the inputs. This numerical room has not been booked in the total forecast.

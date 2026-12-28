# Restricted direct comparison for unaligned restarts

**No row total approaches booking in this comparison.** At degree seven the highest share is 56.49% on row 9. At degree ten the largest share among the six rows checked is 62.41% on row 11. These shares measure only the retained proof terms. They cannot establish the actual game value or show how much room remains.

At degree seven 89 cells exceed booking by a combined 0.328332 μG. At degree seven the largest excess occurs at row 11, date 8, width 32 with 0.679979 against 0.620896 μG. At degree ten the same date and width on row 16 give 3.06088 against 2.33676 μG. Row 16 moves from no cells over to seven over. The degree cutoff matters.

## Degree seven across all rows

Each row covers 47 cells. Prices are in μG. The last column counts individual cells whose combined estimate exceeds their own booking.

| Row | Booked | e=0 | e>0 | Total | % booked | Cells over |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5.1498413e-05 | 3.0984074e-06 | 0 | 3.0984074e-06 | 6.02 | 1 |
| 1 | 0.00047302246 | 0.00014060911 | 5.0243428e-06 | 0.00014563346 | 30.79 | 3 |
| 2 | 0.0052595139 | 0.0018476569 | 0.00020135168 | 0.0020490086 | 38.96 | 3 |
| 3 | 0.037003517 | 0.01346062 | 0.0026706297 | 0.01613125 | 43.59 | 6 |
| 4 | 0.1827879 | 0.066509428 | 0.019914138 | 0.086423565 | 47.28 | 7 |
| 5 | 0.68748093 | 0.24587098 | 0.10034235 | 0.34621333 | 50.36 | 6 |
| 6 | 2.086688 | 0.7207228 | 0.37716233 | 1.0978851 | 52.61 | 8 |
| 7 | 5.2369413 | 1.7409823 | 1.1196105 | 2.8605928 | 54.62 | 8 |
| 8 | 11.26949 | 3.5621683 | 2.7263533 | 6.2885217 | 55.80 | 9 |
| 9 | 21.104963 | 6.3023718 | 5.6197961 | 11.922168 | 56.49 | 9 |
| 10 | 35.245527 | 9.7989441 | 10.002892 | 19.801836 | 56.18 | 8 |
| 11 | 53.254784 | 13.563994 | 15.636946 | 29.20094 | 54.83 | 7 |
| 12 | 73.263454 | 16.895858 | 21.735077 | 38.630935 | 52.73 | 7 |
| 13 | 91.718647 | 19.109949 | 27.209232 | 46.319181 | 50.50 | 3 |
| 14 | 105.6525 | 19.776483 | 30.956786 | 50.733269 | 48.02 | 3 |
| 15 | 112.95974 | 18.850175 | 32.299856 | 51.150032 | 45.28 | 1 |
| 16 | 113.25326 | 16.643988 | 31.09138 | 47.735369 | 42.15 | 0 |
| 17 | 107.02866 | 13.682746 | 27.864511 | 41.547257 | 38.82 | 0 |
| 18 | 96.295555 | 10.519911 | 23.326579 | 33.84649 | 35.15 | 0 |
| 19 | 83.323518 | 7.5947574 | 18.348516 | 25.943274 | 31.14 | 0 |
| 20 | 70.457827 | 5.167039 | 13.689179 | 18.856218 | 26.76 | 0 |
| 21 | 57.64949 | 3.3235857 | 9.8380377 | 13.161623 | 22.83 | 0 |
| 22 | 48.128557 | 2.027168 | 6.8258909 | 8.8530589 | 18.39 | 0 |
| 23 | 39.304298 | 1.1755923 | 4.5878804 | 5.7634727 | 14.66 | 0 |
| 24 | 29.779428 | 0.64979177 | 2.1230795 | 2.7728713 | 9.31 | 0 |
| Sum | 1157.9264 | 171.43406 | 285.5019 | 456.93596 | 39.46 | 89 |

## Degree ten on selected rows

Rows 8 through 12 surround the highest degree-seven share. Row 16 includes the largest single booking. This uses the degree of the original [date 11](ThreeGridJ11.md) directed comparison. The separate first-use prices for that aligned date are outside this table.

| Row | Booked | e=0 | e>0 | Total | % booked | Cells over |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 11.26949 | 3.7224918 | 2.9155579 | 6.6380497 | 58.90 | 9 |
| 9 | 21.104963 | 6.7037301 | 6.1578744 | 12.861604 | 60.94 | 10 |
| 10 | 35.245527 | 10.640599 | 11.26729 | 21.907889 | 62.16 | 10 |
| 11 | 53.254784 | 15.0783 | 18.159186 | 33.237486 | 62.41 | 10 |
| 12 | 73.263454 | 19.276919 | 26.091368 | 45.368288 | 61.92 | 10 |
| 16 | 113.25326 | 21.524472 | 43.447397 | 64.971869 | 57.37 | 7 |

## What is measured

This is the [Six](ThreeGridSix.md) direct comparison with [Screen](ThreeGridScreen.md) prices extended to the 47 cells per row with at least one extra-marker restart. It measures a restricted proof calculation. It does not measure the game probability. Neither actual room lost nor slack for rebooking follows from the comparison. The separate [restart screen](ThreeGridRestartScreen.md) uses a chosen suffix policy, broader opening prices and different restrictions. Its large totals are not forced charges.

Run from docs/reduction/scripts with the [Pairs](ThreeGridPairs.md) toolchain.

```
python3 -I -B three_grid_restricted.py 7 > restricted
python3 -I -B three_grid_restricted.py --report < restricted
python3 -I -B three_grid_restricted.py 10 8 9 10 11 12 16 > sensitivity
python3 -I -B three_grid_restricted.py --sensitivity < sensitivity
```

Arguments are degree and optional row numbers. Each line gives row, date, width, booking and successive terms starting at e=0. The report checks all 1,175 keys and compares each e=0 value to the published degree-seven Screen within its decimal precision.

## Extension to positive lengths

Keep the [Row](ThreeGridRow.md) prefix, delayed recycling, sampling of the three named roles and closing colors. At positive length e forbid service at both j and j+e, require direct passes elsewhere strictly before j+e and drop later demands. Keep the full last word for releases. At e=0 keep the old final-word mask unchanged.

For a required extra, reserve one original name before the prefix, with no service from that name. For n originals the multiplicity is n times the ordered triple count from n−1. Eligibility, atom fractions and row weights still use n. For generation a at site h=j+1+e+a use floor(w·2^h/2049)/(w·2^h) times the fraction for idle, with an additional factor 3·2^a/1024 for active. Deny A and divide D by three on this name, just as on the other named roles. Where no extra is required use the original label count and no fourth factor.

Use the proposed three-role prices and the direct forward minimum separately for each shape and length. Combine the extra atoms for a given length **before** the minimum. This pooling can increase the estimate compared with minimizing separately by atom. Other restrictions omit positive terms, including histories in which the extra supplies earlier service. Small counts can give zeros from the site floor or the direct-service restriction. The new terms have no claimed lower or upper direction. In particular this is not a certified extension of the zero-restart argument.

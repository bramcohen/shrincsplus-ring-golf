# Direct proof-cost estimates across all 25 rows

**At degree seven no row reaches half of its booking.** The largest fraction is 47.83% on row 8. The estimated total is 609.02339 μG against 1805.2526 μG booked. The restriction matters increasingly as the available degree grows. In particular, the small shares at high rows are not evidence of free budget.

These are estimates of the cost of a restricted proof calculation. The available calculations do not identify a true game value. There is no justified conversion of the omitted terms into a relative error or an estimate of slack.

## Compare like sets of cells

Use the 27 cells in each of rows 0 through 10 in [Aligned](ThreeGridAligned.md). The upper column uses that conditional paper calculation with first-use and UnitReturn. Difference is upper minus restricted. All prices are in μG.

| Row | Booked | Restricted | Conditional upper | Difference |
|---:|---:|---:|---:|---:|
| 0 | 2.4575042e-05 | 4.0674907e-06 | 4.274305e-06 | 2.0681421e-07 |
| 1 | 0.00033535832 | 0.00016405863 | 0.00015760772 | -6.450907e-06 |
| 2 | 0.0038164498 | 0.0020445045 | 0.0020962644 | 5.1759939e-05 |
| 3 | 0.026617948 | 0.014306225 | 0.016022274 | 0.0017160496 |
| 4 | 0.12936823 | 0.068313984 | 0.083851193 | 0.015537209 |
| 5 | 0.47733274 | 0.24508678 | 0.32998907 | 0.084902285 |
| 6 | 1.4196891 | 0.69969951 | 1.0312357 | 0.33153616 |
| 7 | 3.4858812 | 1.6511561 | 2.6621196 | 1.0109635 |
| 8 | 7.3336154 | 3.3089473 | 5.8335626 | 2.5246153 |
| 9 | 13.410449 | 5.7485692 | 11.074375 | 5.3258063 |
| 10 | 21.8561 | 8.7956344 | 17.546186 | 8.7505515 |

Row 10 gives 8.7956 restricted against 17.5462 under the fuller calculation. On row 1 the ordering reverses. There is no contradiction. The restricted comparison keeps the older opening prices, pools extra atoms before the forward minimum and omits histories. The new calculation uses different payment rules. These columns cannot serve as two ends of a rigorous interval.

## All 72 cells per row

Here the comparison is against the original bookings. Conditional uppers covering the same full rows have not been established by the 297-cell calculation. The last column counts cells exceeding their original individual bookings in this diagnostic.

| Row | Booked | e=0 | Positive e | Total | % booked | Cells over |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 7.1388436e-05 | 5.7752089e-06 | 4.5700572e-08 | 5.8209094e-06 | 8.15 | 2 |
| 1 | 0.00086466735 | 0.00027101784 | 1.2241332e-05 | 0.00028325918 | 32.76 | 5 |
| 2 | 0.0097916266 | 0.0035555112 | 0.00031109491 | 0.0038666061 | 39.49 | 5 |
| 3 | 0.068706621 | 0.025738583 | 0.0035153807 | 0.029253964 | 42.58 | 8 |
| 4 | 0.33704316 | 0.12624913 | 0.024202181 | 0.15045131 | 44.64 | 9 |
| 5 | 1.2568995 | 0.46337166 | 0.11643865 | 0.57981031 | 46.13 | 8 |
| 6 | 3.7805792 | 1.3492251 | 0.42482257 | 1.7740477 | 46.93 | 10 |
| 7 | 9.3922986 | 3.2395035 | 1.2356525 | 4.475156 | 47.65 | 9 |
| 8 | 19.984103 | 6.5925115 | 2.9655402 | 9.5580517 | 47.83 | 10 |
| 9 | 36.984163 | 11.608254 | 6.0462622 | 17.654516 | 47.74 | 10 |
| 10 | 60.983139 | 17.973108 | 10.671671 | 28.644779 | 46.97 | 8 |
| 11 | 90.776106 | 24.788172 | 16.571675 | 41.359848 | 45.56 | 7 |
| 12 | 122.87458 | 30.779349 | 22.912107 | 53.691456 | 43.70 | 7 |
| 13 | 151.42241 | 34.717522 | 28.556629 | 63.27415 | 41.79 | 3 |
| 14 | 171.68863 | 35.843989 | 32.369702 | 68.213691 | 39.73 | 3 |
| 15 | 180.79952 | 34.096619 | 33.665965 | 67.762584 | 37.48 | 1 |
| 16 | 178.29429 | 30.055015 | 32.316178 | 62.371193 | 34.98 | 0 |
| 17 | 165.50949 | 24.672763 | 28.887831 | 53.560594 | 32.36 | 0 |
| 18 | 146.21214 | 18.947456 | 24.126848 | 43.074305 | 29.46 | 0 |
| 19 | 123.8347 | 13.666144 | 18.9366 | 32.602744 | 26.33 | 0 |
| 20 | 102.16469 | 9.2908808 | 14.096697 | 23.387577 | 22.89 | 0 |
| 21 | 81.481887 | 5.9729232 | 10.105177 | 16.0781 | 19.73 | 0 |
| 22 | 66.006289 | 3.6417455 | 6.992026 | 10.633771 | 16.11 | 0 |
| 23 | 52.338186 | 2.1114713 | 4.6861588 | 6.7976301 | 12.99 | 0 |
| 24 | 39.051978 | 1.1670106 | 2.1785127 | 3.3455233 | 8.57 | 0 |
| Sum | 1805.2526 | 311.13286 | 297.89054 | 609.02339 | 33.74 | 105 |

## Reproduction

Use the [Restricted](ThreeGridRestricted.md) calculation on the 1,175 cells with some extra-marker case. For the 150 cells at dates 25 and 26, add every positive restart without reserving an extra. Use the 475 aligned terms from the published [Screen](ThreeGridScreen.md) after column at its displayed precision. All 1,325 unaligned zero-length terms are checked against Screen. The 25 booking sums must match the exact row ticks. Use the [Pairs](ThreeGridPairs.md) toolchain in docs/reduction/scripts.

```
python3 -I -B three_grid_restricted.py 7 > extra
python3 -I -B three_grid_restricted.py --tail > tailrows
python3 -I -B three_grid_restricted.py --compare < extra
cat extra tailrows | python3 -I -B three_grid_restricted.py --all-rows
```

The first two commands also take row numbers for separate runs. Concatenate complete outputs once per row. See the [Lean plan](ThreeGridLeanPlan.md) for how to separate verification of the rebooked table from proof of the prices.

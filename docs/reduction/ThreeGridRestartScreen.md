# Screening unaligned restarts

The [early comparison](ThreeGridRestarts.md) covers the 32 unaligned cells flagged in [Screen](ThreeGridScreen.md) at full degree. Here we extend the comparison to every unaligned cell using a degree-nine cutoff. Both calculations use the original cold prices. **These tables are diagnostics only.** They mix omitted histories with enlarged fees and floating-point sums. Neither the excesses nor the savings certify a change to the ledger.

All values are in μG. Before and after both include all eligible lengths. After is also split at e=0. The first table covers 47 cells per row at dates 4 through 24 including the 14 mixed cells on row 24 whose length-three restart has no extra. The second covers the six cells per row at 25 and 26.

Date 8 alone contributes 3132.8 after against 172.77 booked, with only 273.64 from e=0. The largest cell is row 16 at date 8 and width 16. Its 289.526 splits into 25.060, 147.443, 72.895 and 44.128 for e=0 through 3 against a single booking of 13.444. This makes it useful for checking how much is charged for the extra, particularly when eligibility is relaxed to an entire release class.

## Reproduction

Run from docs/reduction/scripts with the [Pairs](ThreeGridPairs.md) toolchain.

```
python3 -I -B three_grid_restart_screen.py > cells
python3 -I -B three_grid_restart_screen.py --report < cells
```

Optional row numbers restrict the first command. Each record contains row, date, width, booking, before, after and successive after terms starting at e=0. The report checks the complete set and each split. A separate row 6 run matched all 53 records of the batched computation.

## Scope

Use the half-scale policy at the actual row degree i+5 but retain only suffix terms of degree at most nine. Use the two named-role schedules from the early comparison, retaining B and idle one. For the prefix sum only direct service. Exclude visits at the original miss and at a positive restart miss, and require service up to the latter or through the word for e=0. Start the carrier at j+1. Omit selected outer pairs, returns and hot closing options.

For cut b, before b−8 allow up to nine initial or newly activated labels cumulatively. Choose three roles by sampling departures and unused owners. Give a departing role weight 0, 4, 2 or 1 in units of 1/2048 for gaps below 8, 8–9, 10 or at least 11 from release to j+1. Use the larger of the two marker site prices for unused names. Normalize by the count of unordered triples and restore ordered multiplicity at settlement. At b=8 remove the three names before sampling owners as in the early comparison. In the last two words allow nine activated ordinary labels apart from the roles, plus the carrier.

Use [Reserved](ThreeGridReserved.md) rates for release classes through b−12, b−11 through b−8, b−7 through b−5 and b−4 onward. Include D. For unused owners take the site rate at b plus the sum of earlier site rates divided by 512. Assign any required extra exactly once as in the early comparison, allowing each release class its earliest possible date and including cold carrier exits in the multiplicity. The suffix and prefix use rational or integer arithmetic before settlement, which uses binary64.

## At least one extra-marker case

| Row | Booked | Before | After, e=0 | After, e>0 | After, total |
|---:|---:|---:|---:|---:|---:|
| 0 | 5.1498413e-05 | 0.000162208 | 2.9018161e-05 | 8.3112196e-06 | 3.732938e-05 |
| 1 | 0.00047302246 | 0.0059924613 | 0.00087956376 | 0.00058785154 | 0.0014674153 |
| 2 | 0.0052595139 | 0.083317441 | 0.010784371 | 0.010568186 | 0.021352557 |
| 3 | 0.037003517 | 0.66785714 | 0.07856794 | 0.099009452 | 0.17757739 |
| 4 | 0.1827879 | 3.6583289 | 0.3976442 | 0.60603798 | 1.0036822 |
| 5 | 0.68748093 | 15.019772 | 1.5255203 | 2.707221 | 4.2327412 |
| 6 | 2.086688 | 48.818247 | 4.6673457 | 9.4255803 | 14.092926 |
| 7 | 5.2369413 | 130.67489 | 11.828933 | 26.735372 | 38.564305 |
| 8 | 11.26949 | 295.38821 | 25.4727 | 63.537287 | 89.009987 |
| 9 | 21.104963 | 576.25209 | 47.479388 | 129.68245 | 177.16183 |
| 10 | 35.245527 | 988.23146 | 77.938222 | 231.60905 | 309.54727 |
| 11 | 53.254784 | 1516.0859 | 114.35919 | 368.42564 | 482.78483 |
| 12 | 73.263454 | 2104.8761 | 151.68792 | 528.20461 | 679.89253 |
| 13 | 91.718647 | 2665.6289 | 183.68827 | 689.57733 | 873.2656 |
| 14 | 105.6525 | 3100.8691 | 204.62391 | 825.90098 | 1030.5249 |
| 15 | 112.95974 | 3315.6223 | 209.74233 | 908.77475 | 1118.5171 |
| 16 | 113.25326 | 3322.6719 | 199.71029 | 932.78951 | 1132.4998 |
| 17 | 107.02866 | 3086.4633 | 177.3193 | 890.97105 | 1068.2903 |
| 18 | 96.295555 | 2732.4402 | 148.84789 | 808.79831 | 957.64619 |
| 19 | 83.323518 | 2195.6424 | 115.71909 | 671.96354 | 787.68263 |
| 20 | 70.457827 | 1641.2406 | 83.266275 | 519.67288 | 602.93915 |
| 21 | 57.64949 | 1210.9992 | 56.818258 | 394.77606 | 451.59431 |
| 22 | 48.128557 | 875.35718 | 36.789354 | 293.57368 | 330.36303 |
| 23 | 39.304298 | 613.80399 | 22.738489 | 211.46831 | 234.2068 |
| 24 | 29.779428 | 282.17744 | 13.568863 | 94.389045 | 107.95791 |
| Sum | 1157.9264 | 30722.679 | 1888.2795 | 8603.6988 | 10491.978 |

## No extra-marker case

| Row | Booked | Before | After, e=0 | After, e>0 | After, total |
|---:|---:|---:|---:|---:|---:|
| 0 | 2.9443763e-06 | 9.3828726e-06 | 1.5964878e-06 | 1.1719931e-06 | 2.7684809e-06 |
| 1 | 9.2526199e-05 | 0.00026650308 | 4.6320336e-05 | 3.5029378e-05 | 8.1349714e-05 |
| 2 | 0.0011276503 | 0.0030458962 | 0.00053704428 | 0.00041652403 | 0.00095356832 |
| 3 | 0.0080978128 | 0.020771916 | 0.0037033706 | 0.0029372866 | 0.0066406573 |
| 4 | 0.040162032 | 0.098726672 | 0.017784965 | 0.014391124 | 0.032176089 |
| 5 | 0.15052223 | 0.35745001 | 0.064955177 | 0.053526162 | 0.11848134 |
| 6 | 0.45392779 | 1.0362532 | 0.18979375 | 0.1590077 | 0.34880145 |
| 7 | 1.124661 | 2.4970011 | 0.46055407 | 0.39177238 | 0.85232645 |
| 8 | 2.3708083 | 5.1380493 | 0.95312178 | 0.82237541 | 1.7754972 |
| 9 | 4.3398918 | 9.193251 | 1.7144903 | 1.4987832 | 3.2132736 |
| 10 | 7.0461227 | 14.541246 | 2.7243647 | 2.4105043 | 5.134869 |
| 11 | 10.206208 | 20.672553 | 3.8823427 | 3.4741438 | 7.3564865 |
| 12 | 13.338852 | 26.657308 | 5.0104722 | 4.5320983 | 9.5425704 |
| 13 | 15.843126 | 31.370506 | 5.9010041 | 5.3920536 | 11.293058 |
| 14 | 17.311516 | 33.801275 | 6.3798121 | 5.884959 | 12.264771 |
| 15 | 17.610572 | 33.853812 | 6.3932545 | 5.9520731 | 12.345328 |
| 16 | 16.626966 | 31.543182 | 5.9472943 | 5.5879121 | 11.535206 |
| 17 | 14.657913 | 27.154099 | 5.1347865 | 4.8659867 | 10.000773 |
| 18 | 12.197253 | 22.140455 | 4.1869937 | 4.0029482 | 8.1899418 |
| 19 | 9.4911858 | 16.638364 | 3.1690679 | 3.0523488 | 6.2214167 |
| 20 | 7.0012238 | 12.060439 | 2.2916163 | 2.2250034 | 4.5166197 |
| 21 | 4.8880471 | 8.2592645 | 1.5686674 | 1.5346013 | 3.1032687 |
| 22 | 3.2890218 | 5.4254218 | 1.0257397 | 1.011904 | 2.0376436 |
| 23 | 2.0961261 | 3.4123271 | 0.64157415 | 0.63828868 | 1.2798628 |
| 24 | 1.2792861 | 2.1079038 | 0.39114323 | 0.39328734 | 0.78443057 |
| Sum | 161.37271 | 307.98298 | 58.053122 | 53.901359 | 111.95448 |

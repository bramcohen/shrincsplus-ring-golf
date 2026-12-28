# Within-row coverage for the 88 early restart cells

**All eleven rows fit for this subset, conditionally.** Keep the existing total of the eight early cells at dates 4, 5 and 6 in each row plus the following width-16 cells in that row. Use the conservative date-11 charge throughout. Add date 19 in rows 7–10 and date 23 in rows 9–10. This uses 105 cells. The other cells retain their bookings and still require their own upper calculations.

The arithmetic assumes the new first-use opening inequality, the joint target average before the grid comparison and the conditional return vectors in Slots. In particular the double-unit gap-nine exception still needs its physical comparison. These amounts do not certify the existing Lean grid.

Each column gives original booking minus conditional charge in ticks. A dash means that the cell is outside this transfer. There is no transfer between rows.

| Row | Eight early cells | Date 11 | Date 19 | Date 23 | Balance |
|---:|---:|---:|---:|---:|---:|
| 0 | 30,173 | 10,020 | – | – | 40,193 |
| 1 | 41,586 | 206,142 | – | – | 247,728 |
| 2 | 129,444 | 1,826,838 | – | – | 1,956,282 |
| 3 | -298,830 | 10,090,458 | – | – | 9,791,628 |
| 4 | -6,882,488 | 38,838,879 | – | – | 31,956,391 |
| 5 | -46,021,281 | 111,408,007 | – | – | 65,386,726 |
| 6 | -192,124,345 | 257,188,567 | – | – | 65,064,222 |
| 7 | -626,422,206 | 454,380,035 | 586,217,662 | – | 414,175,491 |
| 8 | -1,610,431,282 | 657,245,351 | 1,140,602,010 | – | 187,416,079 |
| 9 | -3,489,098,963 | 707,803,273 | 1,915,973,453 | 948,431,700 | 83,109,463 |
| 10 | -6,415,545,327 | 556,403,107 | 3,717,068,636 | 2,419,977,789 | 277,904,205 |

## Reproduction

Use the [Pairs](ThreeGridPairs.md) toolchain in docs/reduction/scripts. All amounts are integer ticks of 2⁻³² μG. With no arguments the script prints the balance before dates 19 and 23, showing conservative and refined savings at date 11.

```
python3 -I -B Uniform2754WorkerThreeRestarts.py --rows 0 1 2 3 4 5 6 7 8 9 10 > early
python3 -I -B three_grid_j11.py --first-use 0 1 2 3 4 5 6 7 8 9 10
python3 -I -B three_grid_rebooking.py 20 > cut20
python3 -I -B three_grid_rebooking.py 24 > cut24
cat early cut20 cut24 | python3 -I -B three_grid_rebooking.py --allocate
```

The last command reads all 88 individual charges and checks their totals against [Restarts](Uniform2754WorkerThreeRestarts.md). It takes the date-11 prices from [First use](Uniform2754WorkerThreeFirstUse.md). For each later cut it reads the lines beginning with `price` and verifies the original bookings. Each covered row gets the computed upper at every included cell, with the remaining ticks assigned to date 11. The code checks conservation and coverage and emits no proposed prices for a short row. Other cells keep their original bookings.

## Conditional comparison at dates 19 and 23

Use width 16, b=20 or 24, aligned date b−1, n=i+4, full degree n+1 and the scale 1/2 policy. Take the [seven changes](ThreeGridChanges.md), [Slots](ThreeGridSlots.md) including the conditional return factors and the first-use opening comparison. Follow the original words at their actual dates. Translate the three final words of the date-27 pilot to b−12, b−8 and b−4. The absolute thresholds for alias reach and the witness site allowance stay unchanged. The multiplier's slot codes identify the relative word. Sampling divides by choose(n,3) and restores the ordered triple count at the end. Initial different owners at these marker dates and releases at least eleven steps old have rate at most 1/2048. Use the original last-word release factors at sampling, which depend only on gap to the aligned marker.

The named roles use the same average over 4,096 common target continuations as at 12, before the grid comparison. At b=20, the first terminal site at 36 is sixteen steps out. At b=24 it is twelve. Test every terminal site, so for lag two at b=24 take at least 2/2048 on each allowed lane, since only ten free steps remain. For other roles at least eleven steps remain. Keep all four lanes and apply the first-word late-mark requirement for each named B count.

For an unused owner or release through b−12, start with 1/2048. Allow a last unselected outer by adding 1/512 times the larger of the sum of unused site rates from 7 through b−1 and the sum of 4, 2, 1, 1, … in units of 1/2048 for gaps 9 through b−2. For releases b−11 through b−8 use 1/512 on A and 1/2048 on B, C and D, plus 6/(2048·512) for the last outer. For b−7 through b−5 use 1/512 on A and B, 1/2048 on C and D. For b−4 through b deny A, use 1/512 on B and C and 1/2048 on D. These are the [Reserved](ThreeGridReserved.md) departure comparisons with the first-use age test where at least eleven steps are free.

## Row 10

Apply the [idle correction](ThreeGridIdleRebate.md) only through b−1. Begin with q^(n−3−l) for l initial centers and refund each oldest-pool activation and active ending. The return inequality is checked again. Use [Outer](ThreeGridOuter.md) for histories with selections in exactly one word. Retain the original allowance of thirteen other names for a coarse selection. For the tracked selection remove an inactive candidate, divide by 52 and charge the site ratio as there. In the penultimate word allow all three previously sampled names with multiplier four each. The final word cannot use an already sampled name as outer. A held name sampled in the same word gets multiplier four and one held from an earlier word has gap at least thirteen to the marker.

On a held ending refund q and allow idle or one active lane. For the active lane take 1/512, reduced to 1/2048 if the lane's earliest site is at least eleven beyond the latest possible outer in that word. Also allow max(0,b−8−d) later last outers at 1/512² for a selection in word d. Round upward on the pilot mesh and take the ceiling in ticks separately for each cell.

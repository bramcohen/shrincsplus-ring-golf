# Aligned cells and early restarts in rows 0 through 10

**All eleven rows fit on these 297 cells under the paper assumptions below.** Take 19 aligned cells and the eight [UnitReturn](Uniform2754WorkerThreeUnitReturn.md) cells per row. Start from the original bookings. This replaces the [earlier transfer](ThreeGridRebooking.md) entirely. It makes no claim about the other 45 cells per row. No transfers between rows or reserve or prune debits enter.

## Aligned cells

Amounts are ticks of 2⁻³² μG. A balance is booking minus charge. Over counts individual cells over their original bookings. The comparison uses only the new calculation, with no minimum against older estimates.

| Row | Booked | Charge | Date 7 balance | Other aligned balance | Net | Over |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 72781 | 16539 | 10145 | 46097 | 56242 | 0 |
| 1 | 1284705 | 605438 | 86395 | 592872 | 679267 | 0 |
| 2 | 14622055 | 8009208 | 893367 | 5719480 | 6612847 | 1 |
| 3 | 101383954 | 60909091 | 5799119 | 34675744 | 40474863 | 1 |
| 4 | 490026691 | 317165823 | 25574664 | 147286204 | 172860868 | 2 |
| 5 | 1799146118 | 1241894748 | 83503128 | 473748242 | 557251370 | 3 |
| 6 | 5325602274 | 3860763530 | 220020613 | 1244818131 | 1464838744 | 3 |
| 7 | 13016741324 | 9912793950 | 459063363 | 2644884011 | 3103947374 | 4 |
| 8 | 27246432482 | 21601339129 | 824653755 | 4820439598 | 5645093353 | 4 |
| 9 | 49560950465 | 40771691479 | 1254088188 | 7535170798 | 8789258986 | 4 |
| 10 | 80279332579 | 63569417438 | 1762452402 | 14947462739 | 16709915141 | 4 |

## Combined allocation

The first three columns after the row compare just the eight early cells with the old allocation calculation. UnitReturn is lower on every row. The final three columns cover all 27 cells together. The final balance stays in the row.

| Row | Early booked | Early old charge | Early UnitReturn | Combined booked | Combined charge | Balance |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 32768 | 2595 | 1819 | 105549 | 18358 | 87191 |
| 1 | 155648 | 114062 | 71482 | 1440353 | 676920 | 763433 |
| 2 | 1769472 | 1640028 | 994179 | 16391527 | 9003387 | 7388140 |
| 3 | 12939264 | 13238094 | 7906053 | 114323218 | 68815144 | 45508074 |
| 4 | 65605632 | 72488120 | 42972308 | 555632323 | 360138131 | 195494192 |
| 5 | 250982400 | 297003681 | 175397512 | 2050128518 | 1417292260 | 632836258 |
| 6 | 771915776 | 964040121 | 568359924 | 6097518050 | 4429123454 | 1668394596 |
| 7 | 1955004416 | 2581426622 | 1520922771 | 14971745740 | 11433716721 | 3538029019 |
| 8 | 4251205632 | 5861636914 | 3453621263 | 31497638114 | 25054960392 | 6442677722 |
| 9 | 8036491264 | 11525590227 | 6792389068 | 57597441729 | 47564080547 | 10033361182 |
| 10 | 13591900160 | 20007445487 | 11790877119 | 93871232739 | 75360294557 | 18510938182 |

The allocation raises each short cell to its charge and takes the amount from the largest available positive balances in order, breaking ties by date then width. Across the 11 rows 45 bookings change. The script forms each new packed word in memory, decodes all 132 entries, checks every changed and unchanged value and verifies both the 27 upper comparisons and the original row total. No invoice file is edited.

## Reproduction

From docs/reduction/scripts use the [Pairs](ThreeGridPairs.md) toolchain. The seven runs take the cut as argument and optionally a list of row numbers. The later cuts take several minutes. Only lines beginning with `cell` carry aligned records, in order row, date, width, original price, charge and difference.

```
for b in 4 8 12 16 20 24 28
do
    python3 -I -B three_grid_aligned.py "$b" > "aligned-$b"
done
python3 -I -B Uniform2754WorkerThreeUnitReturn.py --rows 0 1 2 3 4 5 6 7 8 9 10 > early
cat aligned-* | python3 -I -B three_grid_aligned.py --report
cat early aligned-* | python3 -I -B three_grid_aligned.py --moves
```

A move gives row, date, width, old booking, required charge and new booking. Each checked line reports row, number of changed cells and remaining balance.

## Calculation

Retain the [first-use opening](Uniform2754WorkerThreeFirstUse.md), common target average, named A exclusion, and the late-mark test for every named B at the first suffix word. Apply the [UnitReturn](Uniform2754WorkerThreeUnitReturn.md) contraction at every word through 28, before merging the D count. Use the original terminal calculation at 32. The scale is 1/2 at the full degree row+5. The word matrices use integer inclusion and exclusion. Round positive charges up on the 2⁻²⁴⁰ mesh and finish each cell with a ceiling in ticks.

* At 4 use just width 64 and shape 2. Each named site is at h≥5. Among 64·2^h owner-prefix choices any one site has at most ceil(64·2^h/2049) preimages, giving the site cap 1/2048. Before the cut only equal owners can supply the three required passes. Require the original miss and add the centered carrier at the cut. For an unused different owner use 1/(63·16) on A, the different-owner rate at 8 on B, and 1/2048 thereafter. No outer is reachable. Final releases have the usual A exclusion.
* At 8 use the [early prefix](ThreeGridRestarts.md) at date 7 with a single miss, no extra and an aligned carrier. Average the three named roles as at 12. Retain the UnitReturn unit prices on releases from word zero.
* From 12 through 24 use [Rebooking](ThreeGridRebooking.md) at the actual cut. At 12 and 16 the named continuation profile is the same as at 20. The rate of a fixed named site from an unused different owner is at most 1/2048 by fixing each owner and counting prefixes of length at least eleven. At 28 use the pilot's single-site and near credits for the named roles. D is absent from the continuation there, which the script checks.
* At widths 32 and 64 rebuild word four for the actual owner count and first reachable alias. From site seven the width-16 envelope dominates both wider envelopes, checked site by site. For an unused last outer add 1/1920 to the summed site allowance per additional reachable date before seven. A double-unit release may occur at 8−k for width index k. Therefore a selected outer at a site in 17−k through 16 can cost twice the width-16 site allowance. In each affected word multiply the terms containing any selection by two per such site in its alias window. Before enlarging to subsets there is at most one selected outer per date. Subtract the direct matrix using the one-mesh-unit correction of [Outer](ThreeGridOuter.md). This correction also covers an alias just before a word.
* Row 10 at width 16 from cut 16 onward uses the tracked outer and idle corrections in Rebooking. Other rows and widths retain the coarser positive sums.

## Checks and open dependencies

These are conditional paper prices. None of the following checks supplies a Lean proof of the new book.

| Input | Evidence and scope |
|---|---|
| First-use opening | The second math worker supplied [the subset and carry argument](Uniform2754WorkerThreeFirstUse.md). W2 reran its site and cap checks and matched the eleven published date-11 prices. The new opening inequality is still needed. |
| Joint target average | The second math worker placed it [before the grid comparison](Uniform2754WorkerThreeFirstUse.md#3-named-roles). W2 reused the common-target polynomial and adjusted the terminal cap at 24. The order of averaging remains a proof obligation. |
| Unit return | The second math worker supplied [the rule and checker](Uniform2754WorkerThreeUnitReturn.md). W2 reproduced all eleven early totals, ran the gap and factor checks and compared degree five with the reference contraction. |
| Slots | W2 used the [slot vectors](ThreeGridSlots.md) and the release table of [Return rate](ThreeGridReturnRate.md). An independent physical check is pending. The early cells through cut 8 have no such returns. |
| Exceptional return | [Return rate §3](ThreeGridReturnRate.md#3-sum-the-alternatives-at-the-departure) gives a positive-sum pairing for the pilot. W2 checked the numerical allowance and supplied the [larger pairing](ThreeGridLargePairing.md). The independent physical check including the translated cuts is pending. The two-unit bound is false pointwise. |

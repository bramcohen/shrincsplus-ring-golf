# Two allocations for the early restart cells

**Conditional result.** At the cut at 8 the [direct return prices](Uniform2754WorkerThreeUnitReturn.md#6-transfers-inside-one-row) fit the eight early bookings jointly in every row through 10. Only ten of the 88 cells need more than their own booking. Six donors at date 6, width 16 cover them. All 17 later bookings used in [Rebooking](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridRebooking.md#L1-L21) can stay unchanged. These comparisons assume the respective physical inequalities and numerical upper bounds. See [the four proof checks](Uniform2754WorkerThreeUnitReturn.md#7-four-paper-checks-for-the-two-allocations) for the domains of those arguments.

## 1. Compare on the same set of cells

Use original booking minus upper charge in ticks of 2⁻³² μG. The early columns cover dates 4 through 6 at widths 16, 32, 64, except date 4 at width 16. The first uses [Restarts](Uniform2754WorkerThreeRestarts.md#4-replay-and-residual), the second [UnitReturn](Uniform2754WorkerThreeUnitReturn.md#5-reproduction). In the last two columns add exactly the same later balances to each. Those are the conservative [date 11](Uniform2754WorkerThreeFirstUse.md#5-replay) calculation on every row, date 19 for rows 7 through 10, and date 23 for rows 9 and 10, all at width 16.

| Row | Early, original rates | Early, direct return rates | Later | Combined, original rates | Combined, direct return rates |
|---:|---:|---:|---:|---:|---:|
| 0 | 30,173 | 30,949 | 10,020 | 40,193 | 40,969 |
| 1 | 41,586 | 84,166 | 206,142 | 247,728 | 290,308 |
| 2 | 129,444 | 775,293 | 1,826,838 | 1,956,282 | 2,602,131 |
| 3 | -298,830 | 5,033,211 | 10,090,458 | 9,791,628 | 15,123,669 |
| 4 | -6,882,488 | 22,633,324 | 38,838,879 | 31,956,391 | 61,472,203 |
| 5 | -46,021,281 | 75,584,888 | 111,408,007 | 65,386,726 | 186,992,895 |
| 6 | -192,124,345 | 203,555,852 | 257,188,567 | 65,064,222 | 460,744,419 |
| 7 | -626,422,206 | 434,081,645 | 1,040,597,697 | 414,175,491 | 1,474,679,342 |
| 8 | -1,610,431,282 | 797,584,369 | 1,797,847,361 | 187,416,079 | 2,595,431,730 |
| 9 | -3,489,098,963 | 1,244,102,196 | 3,572,208,426 | 83,109,463 | 4,816,310,622 |
| 10 | -6,415,545,327 | 1,801,023,041 | 6,693,449,532 | 277,904,205 | 8,494,472,573 |

The two early charges use the same bookings. On 86 cells the direct return calculation gives a smaller upper charge. The two width-64 cells at dates 4 and 5 in row 0 tie at two ticks each after rounding. For example, on row 10 the early change saves 8,216,568,368 ticks. The later cells contribute the same 6,693,449,532 ticks in either combined calculation. **Do not add the two combined balances.** The proof using only the early columns does not depend on any of the later prices.

## 2. A row inequality with the original table

Keep [tripleCell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeInvoice.lean#L103-L117) as it is. Fix one row. Denote the original allowance on cell c by B(c), in μG. Let U(c) bound the projected price including the row weight and ordered role multiplicity, and put U(c)=0 off the active set. On an active cell the existing chain is

    paid ≤ weight · source ≤ totalEstimate ≤ projectedCell ≤ U.

Use [costBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeLedger.lean#L47-L51), [estimateCell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeFold.lean#L246-L254) and [projectedLe](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeLaunch.lean#L236-L244) for the first three steps. For the last step a revised physical price may start at [uniformBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeUniform.lean#L180-L186), then follow the weighted cover in [Book.paid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeBook.lean#L82-L100) with the new price per pool. This last inequality is the conditional input.

Let A be the set of early cells in the row, empty outside rows 0 through 10. A transfer Δ(c) in μG is supported on A, sums to zero there and satisfies U(c) ≤ B(c)+Δ(c) on A. Then

    ∑ filtered ≤ ∑ B + ∑ over c outside A of max(0, U(c)−B(c)).

Indeed, sum U on A **before** taking positive parts. On its complement use U ≤ B+max(0,U−B). Equivalently, the single check ∑ over A of U ≤ ∑ over A of B suffices without constructing Δ. The same proof works with the larger set in Rebooking or with disjoint covered sets. No saving is used twice.

If the outside sum in every row is at most the reserve plus the pruning debit, [tripleSum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeInvoice.lean#L112-L123) gives the right-hand side of [row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeInvoice.lean#L145-L165). Finish by summing those row inequalities exactly as in [aggregate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeInvoice.lean#L167-L173). The original Invoice requires a nonnegative extra in each cell. A signed transfer cannot be put in that field. This argument proves the row inequality directly, without changing the table. The other cells and formal assembly remain open.

## 3. Replay

The [checker](scripts/Uniform2754WorkerThreeAllocation.py) reads the three local price tables and [packed invoice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeInvoice.lean#L67-L71). It checks the displayed balances, lane dates, common-target products, slot maxima and the numerical bound for a failed all-send test. Run it from the repository root with Python 3.11 or later.

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeAllocation.py
```

For the cell comparison, use the [Rebooking toolchain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridRebooking.md#L23-L35) and its inputs at [3c7e2c1f8](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/scripts/three_grid_rebooking.py#L173-L233). In `docs/reduction/scripts` run the following, writing outputs to a temporary directory.

```sh
work=$(mktemp -d)
python3 -IB Uniform2754WorkerThreeRestarts.py --rows 0 1 2 3 4 5 6 7 8 9 10 > "$work/early"
python3 -IB Uniform2754WorkerThreeUnitReturn.py --rows 0 1 2 3 4 5 6 7 8 9 10 > "$work/unit"
python3 -IB three_grid_rebooking.py 20 > "$work/cut20"
python3 -IB three_grid_rebooking.py 24 > "$work/cut24"
cat "$work/early" "$work/cut20" "$work/cut24" | python3 -IB three_grid_rebooking.py --allocate > "$work/book"
python3 -IB Uniform2754WorkerThreeAllocation.py --compare "$work/unit" "$work/book"
```

The last command checks the 88 and 105 keys, prices and transfers against the original bookings, including conservation with the unchanged entries in all eleven rows. It takes date 11 from the published table as Rebooking does. It does not derive the physical bounds from the prices.

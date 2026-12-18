# Residual cases at loads four through 28

The [integrated ledger](CHAIN_PLAN.md#current-mathematical-forecast) now has an alternative which removes the previous provisional charge of 293.607 μG entirely. The [summary](Uniform2754ChainResidualSummary.csv) lists costs in ticks of 2⁻²⁰ μG. This is a conditional mathematical forecast. The ordinary contribution still uses estimates for some mixed histories.

## What the comparison pays for

Use the same first deeper miss t in 2 through 28 throughout. This corresponds to j in 1 through 27 in the zero-based ledger. Keep minimal triples in the ordinary calculation. The remaining events are the short complete covers of sizes four through nine, the larger complete covers, and incomplete cases. See [the split](../src/Uniform2754OutsideTripleResidualSplit.lean). The smaller loads and other dates stay with the existing branches.

For a complete case choose one of the following two upper calculations for the entire cell, with the choice fixed before any history is sampled.

* The [ordered prefix](Uniform2754ChainRepairPhysicalPositive.md) with q+1 slots includes one auxiliary carrier. Price the remaining tests jointly using the shared suffix. The early column ending in 8 limits this option to sizes four through eight at t=4…26. The column ending in 10 extends it through ten. Both use the [late comparison](Uniform2754ChainRepairPhysicalEndReview.md) through ten at dates 27 and 28.
* The [projected prefix](Uniform2754ChainRepairPhysicalBulk.md) counts distinct owners and up to two repeated marks. It is the only choice for dates two and three or sizes above ten. The last bucket pays twice the sum over sizes at least eleven. The cut is at least ten layers after the first miss. The final guard alone is also available. The calculation uses the same endpoint corrections as the larger loads.

Sizes above q+2 are impossible. With at most ten markers no repeats are possible. The numerical sum conservatively retains some empty cells. Apply 1025/1024 to each selected estimate, round upward and add one tick per cell. This padding is a modeling assumption pending directed arithmetic. Separately [reserve](Uniform2754ChainResidualDebit.csv) both ordered truncations and the projected truncation. No physical overflow beyond 28 real labels is possible. The total of these reserves is 0.039761 μG.

The [carrier comparison](Uniform2754ChainRepairPhysicalCarrier.md) applies only after removing direction-dependent tests from the grant. Its alternatives appear as plain, reflected and stop. No second price for later marker interactions is added to this direct calculation. The validity of that substitution is essential.

## Incomplete cases

The archived low-load incomplete charge totals 281.366118 μG. A [degree-by-degree comparison](Uniform2754ChainRimPostLagGapScale.csv) covers 2,025 width, load and date combinations. Allocate 423 μG in the forecast, rounding above 1.5 times the old charge times 2049/2048. This depends on the archived suffix and owner assignment remaining valid. The estimate must be replaced if those preconditions fail.

## Reproduction

Run from this directory after preparing the common control and the [terminal replay](Uniform2754ChainRepairPhysicalBulkTable.md). BASE contains prefix/plain, prefix/top.in, pack_join, dear, coeff and mark0.txt through mark6.txt. REPLAY contains the merge program and rank and padding tables. NORMAL contains fees.h and mom.in for the normalized projection. OUT must be a fresh path.

    python3 -B Uniform2754ChainResidualReplay.py "$BASE" "$REPLAY" "$NORMAL" "$OUT"
    cmp "$OUT/summary.csv" Uniform2754ChainResidualSummary.csv

The measurements used separate scratch directories above and below load 20. The replay entry point serializes the same jobs. Check the 14,985 complete cells and 2,025 incomplete rows separately. The table credits no new triple savings.

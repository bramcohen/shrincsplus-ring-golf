# Drop the initial degrees before computing a Walk lane

## Approach and estimate

The first-strip floor in RetainFrontFloor2752 applies independently
of the hot and cold split. Use it before evaluating the degree loop
in RetainLanePrice2752, including the case where the loop becomes empty.
In scripts/RetainFloorLane2752.py the count across q = 6 through 19
over b, p, t, D and the split k drops from 176638 to 167629.
This counts positions before the state-dependent filters. It is
neither a timing estimate nor a count of distinct tariff values.

## Proof

Put M = 2 for loads 6 and 7, M = 1 for loads 8 through 19, and
M = 0 otherwise. For r > min(4,q−b) always take M = 0.
At D < M the hypotheses of Low.price_zero in RetainSmallFees2752
hold by the first-strip result for both precisions. Consequently
the factored fee is zero by factored_eq. The same holds with packed
readers by packedTables_eq. No condition on s, p, t or h is needed.
In the split sum both hot terms then have a zero right factor.
So does the cold term, making the entire inner sum zero.

For the sum of f on [0,n), if f vanishes below M, subtract M from
the length using natural subtraction and read f(M+j) instead.
Induct on n. When n < M the new term vanishes and both shortened
lengths are zero. Otherwise both lengths increase by one and the
new terminal index is M+(n−M) = n. Apply this with n = b−p+1.
If b < M every possible p ≤ b gives the empty sum, so the whole
lane can return zero at once. Substitution into the common score
leaves its initial and final prices, multiplier and targets unchanged.

For the count at a removed D, p ranges from zero through q−D,
with p+1 values of t, q−D−p+1 values of b and D+1 splits.
Summing yields (D+1) times the binomial coefficient C(q−D+3,3).
Here the cap of 25 is inactive since any removal requires q ≤ 19.

## Kernel cost

Prove the shifted sum and lane equality once, parametrically in
the cut and fee. The proof needs no numerical reduction of the fee,
reader, hot or cold products or forward state list. Reuse the existing
price equality and ledger equality by rewriting. Only the 64 bit
tests already supplied by RetainFrontFloor2752 carry numerical work.

## Stronger bound used by the evaluator

After the uniform calculation, RetainSlotFloor2752 proves that at
loads 6 through 19 one may add the number of later selected slots to
M whenever r ≤ min(4,q−b). The evaluator uses this stronger value.
The proof above applies for each fixed mask since it only uses
vanishing below the chosen degree. The original counts are lower
bounds on the savings for eligible masks.

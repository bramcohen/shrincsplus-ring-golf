# Eliminate the load-three window

In Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
with Contacts and Batch open, the target is

    theorem earlySmall {j n : ℕ} (hj : j ≤ 34) (hn : n < 4) (k : Fin 3) :
        occurrenceCost (deepAt j) k n ≤ 0

Rewrite by deepSplit j k n. The first summand vanishes by
Major.shapeZero at m = 3, using 3 ≤ 10, j ≤ 37 and n ≤ 3.
After zero_add apply Repair.interiorTiny hj hn k to the second
summand. For equality the reverse inequality follows directly
from occurrenceCost. Each indicator is zero or one, both averages
preserve nonnegativity and Load.capPos gives a nonnegative factor.

All three source modules Uniform2754OrdinaryHistorySplitThree,
Uniform2754OutsideTripleMajorGate and Uniform2754OutsideTripleInteriorCell
remain reachable in the FirstMargin graph with the replacement roots
and signer substitution. No bound for dates after 34 is used.

## Change to FirstWindow

In the expansion of retainedAt at i = 0 (load 3), each summand
at dates 28 through 31 is zero by the preceding equality. Drop
that entire term before restricting to allowed draws. The served
guard already excludes load 3 on dates 1 through 27. Thus take B
over 4 through 28 alone, with no load-three spill or cap premise.
Leave all later dates in their original accounts. The same
subtraction in hM1_of_balance now works with 75 weighted rows.
The 3,721,892,153 tick test is unchanged. This does not establish
the numerical bound for the remaining rows.

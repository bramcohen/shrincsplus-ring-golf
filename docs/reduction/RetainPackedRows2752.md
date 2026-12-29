# Repacking after the forward merge

With fixed load, width and block, [the group key](RetainWalkGroups2752.md)
retains n, the total arrivals, and e, the early arrivals. Remove e from
the key and retain a vector V(e) of the natural incoming masses. At n
use the input function

    M(r) = if r mod (q+1) ≤ n then V(r mod (q+1)) else 0.

For every e ≤ n ≤ q this has M(e+(q+1)(n−e)) = V(e).
The sum over e of the group prices times V(e) is thus one vectorCost
whenever every V(e) ≤ 2^590, by groupCost applied to M. This test
is on the entries **after** merging. It is independent of the original
per-state bounds. If a test fails, use the identity separately for
each base-2^590 limb and add after scaling. With two limbs the only
additional hypothesis is V(e) < 2^1180.

In the [fixed-scale trial](scripts/RetainForward2752.py) at 192 bits,
the last transition at q = 6 has 4349 keys including e and 2387
without e. At q = 9 these counts are 28488 and 11809. To reproduce
the latter count, take the number of distinct (k,x,tx,rem,ty,e+l,inc,seen)
in the group's dictionary. All original dictionary values in these
two trials have fewer than 256 bits. The bound needs rechecking at
other loads.

For the narrow part, extract the coefficient at k directly instead of
constructing the full geometric series. Each signed projection sum
at k equals its natural code by rankEvalEq and calcSumEq. When the
unrestricted mass at k = 0 is zero, the same holds at k by the center
power factor, and every positive-code contribution is zero by
natTotal. Summing the eight choices of the three remaining bits gives
modeEval. The modeMatrixRead digit bound identifies precisely that
value with the k-th word used by quickLane. This substitution preserves
each coefficient inside the repacking step.

## Whole-sweep counts

Across six steps and three widths the same counter gives the
following numbers. For q = 12, call forward(12,u,192,fee) for
each width with a zero fee, since the counts end before the
last dot. No price assertion is needed.

| q | Original keys | Packed rows | Maximum bit length of V(e) |
|---:|---:|---:|---:|
| 6 | 55215 | 30126 | 215 |
| 9 | 354827 | 146969 | 249 |
| 12 | 1377609 | 457422 | 286 |

An entry may exceed the table scale. The mass counted here already
includes the coefficient of the ingress polynomial. The counts
estimate the number of row evaluations, not their kernel running time.

# Interval proofs for the upper schedule checks

RegionOK uses List.range hi even when lo is positive. For the test on
a symbolic j in the range, split on j < lo. The first disjunct solves
the lower prefix. Otherwise lo ≤ j < hi, so checking that the two
endpoints of [2^d+lo, 2^d+hi) lie within one constant schedule piece
suffices. Apply List.all_eq_true and decide_eq_true to package this
pointwise proof for the unchanged RegionOK type. JoinOK only adds
three scalar bounds, also unchanged.

For HT0 and HT2 the largest such intervals start at 256, 128 and 64
and end at twice that start. For HT1 the intervals in schedule
coordinates are [512,992), [496,512), [256,496), [128,248), [64,124),
[248,256) and [124,128). The middle break at 248 changes the modulus
even though capacity stays 81. All thirteen tests have hi at least 60.
Together the original range lengths are 2244. The remaining small
ranges keep their original proofs. This counts avoided list positions,
without predicting a memory or time ratio.

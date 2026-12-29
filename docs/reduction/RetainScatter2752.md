# Checking sparse output tables at 2,752

The [forward sweep](RetainForward2752.md) has 4,168 nonempty outputs
at the last transition of load 6, and 25,646 at load 9. As a check on
the list of output states, it suffices to test one extra value per
step, even when no dense table is available.

At one step let L be the unscaled sum of the old ordinary mass and
the new young mass, as a function of the continuation F. The second
flag passed to F is always true. An output z is the other flag and
a window. Let e_z equal 1 there and 0 elsewhere. For a finite set S
of proposed outputs and a table M, check

    L(1) ≤ ∑ z in S, L(e_z)
    L(e_z) ≤ U M(z)   for z in S,

where U is the integer step divisor. Use the **unrounded** numerators
in the first comparison. Upward rounding on its right could hide a
missing state.

Indeed L is a sum of evaluations with nonnegative integer coefficients.
Split each evaluation into its part on S and its complementary part.
The first test forces the complementary part on the constant 1 to be
zero. Every omitted summand has coefficient zero, so that part vanishes
for arbitrary F. Summing the second tests against F gives the local
transfer used in naturalForward. This also allows unreachable states
in S and covers the empty set. The inductive proof uses only sums,
nonnegative scaling and individual evaluations. It does not require
a bound on F outside S.

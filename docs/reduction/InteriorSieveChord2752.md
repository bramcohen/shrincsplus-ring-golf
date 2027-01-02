# Piecewise bounds for interior sieve charges

This is the mathematical screen for RS-22. Fix `q`, caps, first age,
and all discrete geometry. Vary only the integer rate `r` entering
`Uniform2752InteriorBandSieveUpperRef`. In the nontriple branch the
following argument gives an interval bound for each component of
`wmix (upperRef q r first false K)`. Removing the current witness
declarations and preserving the global price bounds require the two
separate checks below.

## Interval partition and exact inequality

For a fixed profile `(m,c,g)`, put `D = max 1 (4*g*T)`. The
feasibility test in `small` depends on `q,m,c`, not on `r`. At
loop index `k` for which `8k < c` and `m+k < q`, the stopping test is

```
B*(c-8*k)*D ≤ max(0,r-m-k)*3*(4*g)*max(D,(k+1)*1024).
```

If the multiplier of the rate is zero the test stays false. Otherwise
the test changes from false to true at
`m+k+ceil(B*(c-8*k)*D / (3*(4*g)*max(D,(k+1)*1024)))`.
Cut the integer rate window just before every such threshold in the
gap profiles and short menus that are used by the window. Each
resulting closed interval has fixed loop exit `k` for every profile.
The thresholds may include branches the loop never reaches. Such
cuts are safe and may be coalesced when the actual exit vectors agree.
The tests in `levels` depend only on `i,k,D` after this split.

Write `F_j(r) = j! * choose(r,j)`, with the value zero for `r < j`.
The product in `small` at the fixed exit is a nonnegative rational
multiple of `F_(m+k)(r)`: concatenating the initial saturated factors
and the successive factors `max(0,r-m-a)` gives the falling factorial.
Each level before integer rounding is therefore zero or a nonnegative
multiple of this sequence. Its first differences are
`j! * choose(r,j-1)` for `j > 0`, by Pascal, and are nondecreasing.
For `j = 0` the sequence is constant. Linear interpolation between
consecutive integers is consequently convex on the interval. Extend
each level in this way. Sums with nonnegative weights and finite maxima
preserve convexity, including the running maxima in `bestAt`, menu
maxima, and the final maximum over depth. Division by a positive constant
preserves convexity. All linear coefficients in `wmix` are nonnegative.

Let `U(r)` be the actual integer component and `V(r)` the rational
component obtained by removing all ceilings before these sums and
maxima. Then `V(r) ≤ U(r) ≤ V(r) + E` inside the interval, with a
constant rational error `E` constructed below. In particular, for
integer `L < r < H` within a single closed interval `[L,H]`,

```
U(r) ≤ ceil(((H-r)*U(L) + (r-L)*U(H))/(H-L) + E).
```

Use the exact endpoint value at either endpoint, including singleton
intervals. The chord inequality for `V`, endpoint majorization by
`U`, and monotonicity of ceiling are the only required comparison
steps. For a Lean adapter, state the conclusion pointwise for
`d : Nat` with the `getD d 0` component of `wmix`, casting that
integer to `ℚ` before interpolating. Use `L ≤ r`, `r ≤ H` and
`L < H`; handle endpoint lookup outside the interior lemma.

## Rounding error

A rounded level is within one unit of its unrounded value. A finite
maximum of inputs with errors at most one has error at most one,
irrespective of the maximizer. For a main cell at source age `i`,
target age `h`, and column `col`, let `A(i,h,col)` be the sum of
its bin coefficients. For a short cell define `S(i,h,col)` as
the sum of the multipliers of its menu maxima. Either sum may include
terms that always vanish on this interval. In `HRef`, each included
main term contributes rounding error at most
`A(i,h,col)/(FAR*NEAR*T^i)+1`; each included short term contributes
at most `S(i,h,col)/(FAR*NEAR*T^i)+1`. These bounds account for both
the initial level ceiling and the ceiling after normalization. Missing
terms contribute zero. Sum these bounds to bound each `HRef` cell,
then sum over the selected first ages and take the maximum over `h`.
Apply the same nonnegative weights as `wmix` to get `E`. Ceilings
matter even for a trivially linear unrounded level: the sequence
`ceil(r/2)` at rates 0, 1 and 2 is 0, 1 and 1, and the middle
integer exceeds the chord before an outer ceiling.

## Checks before any replacement

The chord theorem alone does not remove the bin data. Proving the
endpoint values by reducing the existing `upperRef` keeps its
coefficient and coverage dependencies reachable. RS-11 regenerates
some of those coefficients already, so counting their original
literals would also double-count its savings.

An independent candidate to screen replaces the low-row distribution
by the exact aggregate coefficient for each `(i,M,eta,col)`. Multiply
that aggregate by the largest relevant level for `(i,M,eta)` over
all permissible low rows. This retains the key and column
stratification and forgets where its mass lies among the low rows.
Nonnegativity proves the upper bound. Even the `i = 0` exact-low
rule is covered by the maximum. A saving requires deriving or
regenerating the aggregate without the old witness slice. A fit
requires comparing the resulting mixture pointwise with the current
permitted tariff or propagating each positive excess through its
actual nonnegative weight to the final budget. The chord lemma
gives no bound on that excess. The short-path columns also have a
separate witness family, so savings in the main terms do not imply
that the short-path columns will be dropped.

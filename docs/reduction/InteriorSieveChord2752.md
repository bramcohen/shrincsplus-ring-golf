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

## Exact regrouping and numerical screen

For a key `(M,eta)`, let `G` be its full possible gap set before
the rate-independent feasibility filters for a particular load and
cap. At positive source age, send each low row `u` to the least
`v ∈ G` with `u ≤ v`, if it exists. For every `g ∈ G`,
`u ≤ g` iff `v ≤ g`. This remains true when only a subset of
`G` supplies a tail at a particular rate. Therefore `bestAt`
is the exact same rounded vector in both rows. Add the coefficients
in each class and distribute that common vector over the resulting
sum. When no `v` exists, the vector is zero. At age zero keep the
coefficient at its own row if it is in `G` and omit it otherwise,
since `bestZero` requires equality with a gap. This regrouping
does not move a ceiling across any sum.

Replaying the reference `bins(i)` for all 34 source ages, the exact
gap-ceiling grouping changes 33,951 low rows to 32,509 and 156,588
column entries to 152,002. The coefficients take 1,679,620 unsigned
varint bytes before grouping and 1,620,985 after grouping. This
59 KB uncompressed reduction overlaps the existing exact bin
regeneration and is smaller than the size target that motivated
RS-22.

For a fixed finite rate window another exact equivalence is equality
of the full rounded best vector at every rate in the window. Zero
vectors throughout the window can be omitted. Grouping by that
equivalence gives the following diagnostic counts. A per-window
table would duplicate common data across windows, and the counts
exclude the profile identifiers and proof.

| Load | Rate window | Active coefficient entries | Grouped coefficient entries |
|---:|:---|---:|---:|
| 7 | 12–21 | 751 | 353 |
| 17 | 20–29 | 35,144 | 18,323 |
| 28 | 39–50 | 116,469 | 57,923 |
| 35 | 58–69 | 148,426 | 66,728 |

The lossy aggregate test summed coefficients within a region and
multiplied them by the componentwise largest rounded vector in
that region. It included the unchanged exact short-path terms.
Moving all valid low rows into one region inflated the worst
sieve component by factors of 2,466,017, 339,393, 43,553 and
6,154 at `(q,r) = (7,16), (17,24), (28,45), (35,64)`.
Regions of four gap units still inflated the worst component by
2.270, 1.236, 1.330 and 1.256 respectively, with 18 of 21
components strictly increased in each sample. These are
diagnostic rates, so the ratios do not bound the impact on
the final weighted budget. Two-unit regions were exact in the
screen. Every endpoint in the large-gap enumeration is even,
every deletion length is even, and truncated subtraction preserves
evenness, so these regions contain at most one occupied low row.

The exact region results give a possible implementation only if
the aggregate generator or another proof eliminates the retained
original coefficient inputs. The lossy screen does not establish
any safe tariff replacement.

## Short-path tree reachability

The `Uniform2752InteriorBandSieveColData*` source also has 198
literal key subtrees and 198 literal accumulator subtrees. A
prefix decoder can exactly recover these constructors. Key buckets
store the common prefix length with the previous retained arc
list, its remaining arcs, a byte for the counts of erased ages
3, 4 and 5, and the group index. Recompute the multiplicity
from the sorted erased ages. Recompute the fee from the retained
boundary arcs. Every erased arc is interior, so deleting it
cannot remove a boundary arc or introduce a new one. For key
nodes retain the decimal pivot significand and exponent. In
the accumulator trees retain the positive difference between
successive leaf indices and their weights. A node may omit a
pivot equal to its first right-hand leaf and records any other
pivot explicitly. Induction on the tree verifies each reading
rule, including the previous index state after finishing a
subtree.

The source pilot at `561069c34d` reconstructed all 396 subtrees
exactly. The literal bodies occupied 1,792,545 bytes and a
whole-byte base-85 encoding occupied 408,890 characters before
decoder and wrapper costs. This is **zero potential savings
on the pinned S2 root**. Its R4 stage contains no
`Uniform2752InteriorBandSieveColData*` module. The surviving
short computation uses the separate short reference path.

# Interior pooling before rounding

This revises the Interior verdict of [FoldReview](FoldReview2752.md).
Pool the true contributions at a common prefix. The two unit examples
remain valid tests of the rejected implication about arbitrary separate
certificates. Neither is needed to bound the true bill.

## Where to change the proof

The current joint_of_route and joint_of_choice require hX with caseX.
The selected BandAssembly.Certified route also demands a separate
numerator. Bypass those interfaces. In Uniform2752InteriorFoldRows,
joint_of_rows and joint_fold take hcs only for the whole pair
(k,q), namely W times the probability of interiorD and Helpers.A
bounded by cs k q. The 75 pair caps and spill ceiling can feed the
unchanged weighted sum. SecurityClose receives just totalCost exactRows.
For each pair use the existing cover and nonnegativity, take averages
and commute finite sums. Partition cases by (e,previous), taking
previous zero at the first endpoint. Bound each group by a single
initial dot product on the pooled over-limit component, scaled by
1/(u^q·2^200). Add groups before applying the weight and pair ceiling.
No use of the old per-case numerators survives in this route.
A per-case bound already rounded through the prefix cannot serve as
the input to this argument. Cut the path proof at the first block.

## The missing invariant at a maximum

At b = ⌊j/4⌋ evaluate the usual suffix, pending changes, first mix
and its upward division. Inject that vector into src b. At b strictly
earlier the local changes are empty, rel is 4, and the same plain
matrix applies. Check equality across the group, including both exit
thresholds. In the price construction t < j uses only t and t+1,
whose prior donors are before j. The special direct offset begins at
j+10. Consequently neither the branch nor the later first date affects
these inputs.

Order the flags by inclusion of their set bits. Check that both
components of every injected vector are increasing in this order
and that every prefix matrix coefficient, keyed by entering row,
exit row and one of the six positions, is increasing in the input
flag. Missing entries are zero. The successor maps 2f mod 8 and
(2f+1) mod 8 preserve inclusion, and the first is below the second.
Both children exist in these blocks. Thus max takes the right child
in **each** unrounded continuation. The resulting operator preserves
order by positivity of each coefficient and of the child values.
Induct downwards from the injection. Both total and over-limit
components stay ordered, including the new term passed to both.
No assumption about independent maximizers is required.

Concretely write L and R for the two total values and l and r for
the two over-limit values. A row with coefficients a,b,t,x,y,z adds

    ((a+x)L + (b+t+y+z)R, a·l + (b+t)r + xL + (y+z)R).

This defines a natural matrix on flattened (flag,count,component)
indices. Divide by the plain block denominator d. The zero vector
handles cases not yet injected. At each block let X be the sum of
these **unrounded prefix** vectors, with the rounded suffix bounds
as sources. Linearity gives X_b = src_b + M_b X_(b+1)/d. The same
proof permits an inequality. Check the order conditions per group,
falling back to the original separate calculation on failed groups.
The cap still needs the completed suffix and physical path proof.

## Lean interface

In Uniform2752.HM1Balance.PrefixFactor at f2a8c055ff,

```lean
theorem step_upper {m n d : ℕ} (hd : 0 < d)
    (M : Fin m → Fin n → ℕ) (x : Fin n → ℚ) (v : Fin n → ℕ)
    (h : ∀ j, x j ≤ v j) (i : Fin m) :
    (∑ j, (M i j : ℚ) * x j) / d ≤ (stepOp d M v i : ℚ)

theorem pool_upper (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) (X : ∀ b, Fin (sz b) → ℚ)
    (k : ℕ) (top : ∀ i, X k i ≤ src k i)
    (step : ∀ b < k, ∀ i, X b i ≤ (src b i : ℚ) +
      (∑ j, (M b i j : ℚ) * X (b+1) j) / d) (i : Fin (sz 0)) :
    X 0 i ≤ (hornerEval sz d M src k i : ℚ)
```

Use the division algorithm to bound the natural sum by d times
ceildiv, then cast and use termwise monotonicity. For pool_upper,
generalize src k in the accumulator to any natural vector above X k.
Induct on k. Apply step_upper and add the source at k−1 for the next
accumulator. At zero use the hypothesis. The initial weights are
nonnegative so the same inequality holds after the final dot.

## Measurements and limits

Run `python3 -I -B docs/reduction/scripts/InteriorPool2752.py`.
Use the dense nine-product visit convention of LowBillDimensions2752
at 0c7ff8993, with two products per mixing alternative. Pool across
all dates in a width, load and endpoint pair before sharding.

| Plan | Cases | Groups | Prefix applications before → after | All products before | Products avoided | Scenario at 10 μs |
|---|---:|---:|---:|---:|---:|---:|
| Fixed | 21,114 | 414 | 69,414 → 2,484 | 857,304,024 | 97,049,880 | 970.499 s |
| Selected | 9,704 | 631 | 31,381 → 2,472 | 391,919,734 | 41,758,452 | 417.585 s |

These are gross counts before order checks, source sums, zero pruning,
fallbacks and any prior sharing. No Lean CPU credit yet. The selected
prefix visit count falls from 5,050,800 to 410,972. The default
check only counts work. Add `--pilot` for the 50 legal fixed-plan
cases at width 16, q=22, e=2, previous=1 using the existing sieve grid.
All order checks passed and the pooled numerator was at most the
separate sum. The SHA-256 of the two decimal numerators separated by
one space and LF-terminated is
`f20b3c0aaae161d44b2d0ff453388f080e9f836a61e3c2e56537895fc8ac872a`.
Supply decimal loads instead for the selected plan.

## Full grid replay

With the ordinary grid recipe, passing all decimal loads from 4
through 28 checked all 9,704 cases and 631 groups. No fallback was
needed. Each group had identical shared matrices, ordered coefficients,
ordered injected vectors and a pooled numerator no greater than the
separate sum. The SHA-256 of the 633 output lines is
`968c91627a5ba3a8baa765191c75ae6aecbb2c8506f915bd114a5e6e7e3f9a8c`.
This tests the invariant. The ordinary grid total exceeds the tighter
target. For the tighter pair caps use `--strict` without load arguments,
which uses Cheap.terminal(g, False) at both guards and Cheap.blend as
in InteriorStrictPairs2752 at ee78985fa. That mode checks the two
integer ceilings of each pair against the corresponding joint cap.

## Strict grid result

The full --strict replay passed 631 groups and 9,704 cases. All 75
pair ceilings were identical between pooled and separate evaluation.
Six equalled their table caps and 69 were strictly smaller. The sum
was 2,220,522,489 ticks on both sides against 2,220,768,243 in
[InteriorJointClosure](InteriorJointClosure2752.md). With 3,752,528
spill ticks this gives 2,224,275,017 ticks (about 2121.233956 μG),
leaving 14,959,031 ticks under 2135.5 μG at unit share. The difference
of 245,754 ticks to the table is present before pooling and cannot
be counted as a pooling saving. This is a numerical check. The
physical link and the formal group certificates are still needed.
SHA-256 of 709 LF-terminated output lines is
`ad9fff8e7c42fa8a36a4081cf5b3e130b6e33e2d8ef52327f88f2283d1f201d4`.

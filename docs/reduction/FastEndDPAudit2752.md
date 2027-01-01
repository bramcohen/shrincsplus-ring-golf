# L.4.1 late dynamic-programming equalities audit

**Verdict SOUND by source inspection at
`115270e05d536404017f8448e07feb65c8134b4a`.**
The audited declarations are `Alias29.FastEnd.dpSecond_eq`
and `Alias29.FastEnd.dpFull_eq` in `FastEndDP2752`.

The grid lookup lemmas establish exact indexing for inclusive
rectangles and triangles by mapped list ranges. The `waysRow`
induction uses a bound `n ≤ 29` on both the returned index and
each recursive summand index `i ≤ n`. The signed grid uses
finite differences only up to its stored order `d ≤ 9`.
In the tail grid the combination indices remain within the
triangle, and the guard `a + b ≤ 4` is the same guard used
by `headVal`. The product is zero in the other branch.
This gives `tailGridEq` with `i + l ≤ 29` and `d ≤ 9`.

In the second grid, each `j ≤ l`, `d < 5` and
`a ≤ i + j` gives `z + d ≤ 8` when `z ≤ 4` and
`a + (l - j) ≤ 29` when `i + l ≤ 29`. These are within
the stored tail rows and widths. In the full grid,
`j ≤ h` and `a ≤ k + j` similarly give
`a + (h - j) ≤ 29` when `k + h ≤ 29`; the
second-grid order is `d ≤ 4`. Thus no default zero result
enters an in-bounds summand. In both grids, `readFast_eq`
replaces the key `(0,29,d)` lookup through the specialized
book by the ordinary `book8` specification, using both book
validity proofs. Other keys are unchanged. The digits use the
same natural division and remainder in the same base.
Each public function directly uses its specification outside
its stored grid, so the equality is universal.

The sparse9 change in the audited revision alters the evaluator
used to validate the book. Its validity conversion rewrites
`fastEvaluate9` by `evaluate_eq_fastEvaluate9`; the two
public DP statements still refer to `book8`. The equalities
do not provide timing or memory evidence for the new validator.
Both root declarations print axioms in the source. No VM or
axiom report was obtained during this audit.

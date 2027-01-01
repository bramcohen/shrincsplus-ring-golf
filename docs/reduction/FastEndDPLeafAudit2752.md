# L.4.1 FastEnd table and DP source audit

**SOUND** for the source statements at
`115270e05d536404017f8448e07feb65c8134b4a`.
Module `FastEndDP2752`, namespace `Alias29.FastEnd`.
The exact conclusions are `dpSecond z i l = second book8 z i l`
and `dpFull k h = full book8 k h`, for all natural arguments.
Empty recorded premise lists are appropriate for these declarations.

## DP domain and equality

The bounded `second` grid uses z ≤ 4 and i + l ≤ 29.
For each inner term its loop has j ≤ l, d ≤ 4 and a ≤ i + j.
Hence z + d ≤ 8 and a + (l − j) ≤ i + l ≤ 29,
so the triangular tail grid contains the accessed row.
In the tail grid, i + l ≤ 29 again bounds both binomial entries.
Its l − b and d bounds admit the signed grid lookup. The
signed recurrence only reads ways rows through its own degree.
The ways convolution at degree d + 1 only reads old entries
at positions i ≤ n ≤ 29. The degree-zero row is exactly the
base coefficient. This proves lookup equality by induction
without interpreting a default cell as a valid table entry.

The bounded `full` grid uses k + h ≤ 29. Its loops have j ≤ h,
d ≤ 4 and a ≤ k + j, so a + (h − j) ≤ k + h ≤ 29 and
k + h − a ≤ 29. These give the needed second-grid and power
lookups. Expanding the scalar sums shows that the optimized
sums retain each integer coefficient, signed difference and
packed-digit extraction. The zero cases of the tail summand
also agree. The wrappers use the scalar definitions out of
the grid. The universal equalities therefore cover the
edges of the triangle as well as all fallback calls.

The additional book at k = 0, j = 29 only changes the route
to the packed values. Both books agree with the same scalar
`Book.readEq` function under their `valid` proofs, so the
exception does not require matching internal tree pivots.

## Sparse evaluator at this revision

The commit changes the book builder and boolean validator,
and leaves the DP proof unchanged. The sparse evaluator fixes
the original two packed inputs at b = 9 and collects the
nonzero terms of the finite 10 × 10 × 10 × 10 index grid.
The collection recurrences prove equality of their integer
sums using reassociation and commutation, so the list order
does not change the result. The stored projected inputs,
cell list and five filtered lists are each compared to
their defining expression by `decide +kernel`. At an
arbitrary degree the filter and the term test agree; the
named five lists specialize that filter. Thus
`evaluate_eq_fastEvaluate9` supplies precisely the equality
that is used to validate book leaves. Validation of the
outer book still uses the slice validity proofs.

The source argument establishes value equality. It supplies
no VM time or memory measurement and does not establish any
change to the build gate. The build at this revision and the
printed axiom results were not verified in this audit.
Certified value delta zero.

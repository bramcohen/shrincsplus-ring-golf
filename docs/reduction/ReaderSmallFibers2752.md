# W19.56 Factoring the 45 replay sums by one coordinate

After W19.54 and W19.55, use merged rows for s < 3 and raw compact
rows otherwise. For s = 1,2,3 take (X,Y) = (C,A) and (i,j) = (m,k).
For the other tables take (X,Y) = (A,C) and (i,j) = (k,m).
Commutativity of integer multiplication preserves every term.
Sort once on X, and partition the list into consecutive groups with
that key. Use a permutation proof for sorting, then the following
invariant in Uniform2754.Small.Packed.Dense.

    abbrev Fiber := ℕ × List (ℕ × ℤ)
    def expandFiber (g : Fiber) : List Weighted :=
      g.2.map fun t => ((g.1,t.1),t.2)
    def innerSum (j : ℕ) (g : Fiber) : ℤ :=
      (g.2.map fun t => t.2 * (t.1 : ℤ)^j).sum

    theorem fiberMoment (i j : ℕ) (xs : List Weighted) (gs : List Fiber)
        (h : xs.Perm (gs.flatMap expandFiber)) :
        moment (fun p => (p.1 : ℤ)^i * (p.2 : ℤ)^j) xs =
        (gs.map fun g => innerSum j g * (g.1 : ℤ)^i).sum

Here Weighted and moment are from W19.55. Generate groups by folding
right over the sorted input. An incoming ((x,y),w) either starts a
singleton group or prepends (y,w) to a head group with key x. In
both cases expanding the result prepends exactly the input row to
the expanded tail. Induction proves equality with the sorted list,
giving h by transitivity. Group uniqueness is unnecessary. Permuting
a list preserves the sum of its mapped integer terms. Split the
flatMap sum by induction on gs using sum_append. Within a group,
induct on its list of pairs and distribute the common X^i over the
sum. The head equation is w·(X^i·Y^j) = (w·Y^j)·X^i by associativity
and commutativity. This proves fiberMoment.

For each j ≤ 8 form the inner sums once. Only for positive j omit
Y = 0 terms. Accumulate the total of all inner sums before filtering.
At i = 0 return this total because even 0^0 = 1. For i > 0 omit
both zero inner sums and X = 0 groups. Those terms vanish by
zero_mul or zero_pow and mul_zero. Generate the group list once and
the nine pairs of total and filtered list via eval%, with kernel
equalities against the grouping fold and the inner reductions. Prove
the outer checks for 0 ≤ i ≤ 8−j and use fiberMoment to recover the
same replay statements, reindexing for the transposed tables. Do
not unfold the sorting proof or inner reductions at each outer check.

Run python3 -I -B docs/reduction/scripts/ReaderSmallFibers2752.py.
It compares both orientations with all 270 direct moments checked
against SmallSeed by ReaderSmallGroup2752.py.

| s | Direct terms | Group by A | Group by C | Chosen |
|---|---:|---:|---:|---|
| 0 | 14625 | 2917 | 2917 | A |
| 1 | 22860 | 18540 | 4732 | C |
| 2 | 31050 | 20178 | 7402 | C |
| 3 | 53415 | 24651 | 16475 | C |
| 4 | 105210 | 51966 | 76586 | A |
| 5 | 88830 | 45630 | 65054 | A |

The selected arithmetic counts are 56710 inner contributions and
72412 positive-exponent outer contributions versus 315990 direct
terms. This excludes sorting, totals, zero tests and all certificate
checks. Model +17000 B incremental for group machinery and checked
tables generated in source, 0 μG and zero CPU credit until measuring
generation, kernel and peak memory. Compare s = 1 first, including
printed axioms and the original bounded and lift checks.

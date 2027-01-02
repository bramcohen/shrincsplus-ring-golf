# Terminal column partition before charging the guard

In Joint.History fix a trace u and cell z=(initial,o), and put n equal
to the final count and h=o.1.val. Use the finite type

```lean
abbrev Columns (n : ℕ) (o : Offsets) :=
  Column × (Fin n → Column) × (Fin o.1.val → Column)
```

The tag of a descriptor, bucket and ticket consists of the actual target
column, the columns of the time-44 centers in toList order and the columns
of guardPerm in its declared order. For totality read these lists with
default the target column. The first length is n by support_fields and
trace_vertex. The second is h by the pair test. Neither default is used
on a contributing descriptor. Let accepts o tag be the natural score in
orderedCount. Show it equals one on each contributing descriptor using
maskMove and scoreMap as in JointDark. For the center tuple induct on
the list with length n. For guardPerm read the mapped ofFn list by
getD_eq_getElem and getElem_ofFn. The sum of accepts over all tags is
exactly orderedCount by two applications of Fintype.sum_prod_type.

Write preGuard for g1 times the date product of g2 times the arrival
product of g3 on the recorded fields, with no g4 factor.
Every nonzero family mass is preGuard / h!. Indeed choose a nonzero
summand, invert fill, use DrawData.mass_fill and Source.paidOrder.
The latter forces the enabling condition of orderMass and identifies
the size in its factorial. Keep the nonzero mass filter in the partition.

Let columnDraw S c u z t be the sum of preGuard over the same live
members as pairDraw, further filtered by their tag t. Prove

```lean
theorem columnSplit (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      ∑ t, columnDraw S c u z t a r / (z.2.1.val.factorial : ℚ)
```

Partition by the tag via sum_fiberwise_of_maps_to. Apply the factorial
identity within each part and move division past the finite sum.
If accepts differs from one the part vanishes. Thus a sufficient bound
on normalized k (columnDraw S c u z t) for each accepted tag is

    (16*2^k-1)^(q-initialCount) * g(finalFlag)^h * 2^200 * product
    / (1020^(1+n+h) * 2048^h).

Apply normalized_cover with the score times this bound divided by h!.
Normalization commutes with constant division by linearity of both
averages. Factor out the common terms, cast the score sum and recover
exactly allowance k q u g o times product. No uniformity of the actual
columns conditional on u is assumed. The per-tag estimate is sufficient
and may be stronger than the aggregate one.

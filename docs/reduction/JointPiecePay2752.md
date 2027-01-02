# A pair per weighted row (6.2.2.13)

For an input M assume the free bit is valid and disjoint from the
required mask. For a given source row, use a pair p shared across
all demands being compared at the key n,h,m. Let atKey select p
if c=n, j=h and t=m.toNat and the zero pair otherwise.

For a core row (c,j,t,y) with t≤1 suppose an intermediate count
list x is bounded by y under getD with zero default. Suppose p is
componentwise bounded by split mk M c j x, each component multiplied
by coreScale M j then divided by den. Then

    Fits (atKey n h m c (min j M.l) t p)
      (localFee den n h m (coreParts mk M (c,j,t,y))).

Use splitMono and masksLen on the charges, then monotonicity under
multiplication and rational division by a nonnegative natural.
The resulting two inequalities imply the sum inequality by addition.
Apply coreFee, with both sides zero on a key mismatch.

For tail (c,j,t,terms) with t≤1 require p nonnegative on both sides
and only p.left+p.right ≤ scaled den (matrixCap M * tailEval M c terms).
Then

    Fits (atKey n h m c j t p)
      (localFee den n h m (tailParts mk M (matrixCap M) (c,j,t,terms))).

Each individual inequality follows from the sum by nonnegativity
of the other part. Apply tailFee. Thus the inputs to crossSum
need no comparison of maxima with the shared tail apportioned
twice. In the core one may always take x=y if the intermediate
counts are already the rounded field vector.

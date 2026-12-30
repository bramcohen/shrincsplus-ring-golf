# Exact rank sums with bounded input limbs

## Approach and estimate

Use the existing 1363-bit packed rank words without widening them
to the precision of the input vector. Process a long vector in
590-bit limbs, then combine the output digits before constructing
any successor state. At most one output per survivor count, flag
and tag is needed. Use this only if the number of input and output
digit visits is smaller than the size of the rectangular table of
[RankDot](RetainRankDot2752.md), and only when the sum of the entries
needs more than two limbs. The guard is for cost alone.

For a test with 29 input and output positions and 6250-bit entries,
11 passes visit 319 input and 319 output positions per tag, compared
to 841 matrix entries and one wide multiplication in the original
method. At six inputs and fifteen outputs with 2904-bit entries the
corresponding counts are 30+75 and 90, so retain the original method.
These are operation counts. The comparison of synthetic rows in
scripts/RetainRankLimbs2752.py checks both methods against ordinary
scalar sums. The largest synthetic row entry has at most 512 bits.
For the actual rank inputs use the existing row theorem.

## Proof

For a nonnegative vector V indexed by 0 through n let K be one plus
the integer quotient of floor(log₂(sum V)) by 590, taking log₂(0)=0.
Every entry is at most the sum, which is strictly below 2^(590 K).
The digit expansion of each V(e) therefore gives

    V(e) = ∑_{j<K} Vⱼ(e) 2^(590j),    0 ≤ Vⱼ(e) < 2^590.

Apply the existing vectorValue theorem to each Vⱼ. Its short case
is cachedRow because all entries fit. Multiply by 2^(590j) and sum.
Distribute over the dot product and exchange the two sums to obtain
the dot product for V. If the row is out of range, vectorPrice is
zero and the evaluator returns the empty list.

For each outgoing flag and tag and survivor index s, read the
1363-bit digit s from cachedBill applied to Vⱼ. Multiply by
2^(590j), sum these values, then emit one successor for s, with
the usual tag reset at the last survivor. This has the same value
as summing all the separately scaled emitTag results because the
destination does not depend on j. The stage scale is also independent
of j and can be applied after all eight tag outputs are concatenated.
Thus the result is exact for arbitrary test prices and can replace
the row emitter in the grouped transition by bundle_eq.

## Lean cost

Use cut_eq_sum and the log₂ bound, one symbolic sum exchange for
the vector, another for the survivor digits, and the eight fixed
choices of flag and tag. Use shift-left to scale the extracted
digits. The proof uses no large numerical reductions. The stored
rank words have the same size for every input precision.

## Observed choices

Run scripts/RetainRankVisits2752.py to inspect two forward sweeps.
The terminal price is unused. The count is based on the digit width
of the sum of the vector, which may exceed the maximum entry width.
At load six width 64, six of the 2387 vectors of step six need more
than two limbs by this test. None select the new branch. At load
ten width 16 the results are below. Matrix and visit counts cover
only the selected vectors and one output flag and tag. No vector
selects this branch in the first three steps.

| Step | Vectors | More than two limbs | Selected | Matrix entries | Limb visits |
|---:|---:|---:|---:|---:|---:|
| 4 | 17766 | 22 | 22 | 1954 | 1242 |
| 5 | 17770 | 17770 | 1258 | 66788 | 55233 |
| 6 | 17770 | 17770 | 1258 | 66788 | 55233 |

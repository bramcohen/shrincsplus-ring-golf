# Aggregate identical slot polynomials before the FinalP rank fold

The replacement can supply the same `RankStepHoldsNarrow sharedEBank`
instance. Preserve the 21 slices, the selected edge for each output
pair, the 17 prefix inequalities, and every normalization in
`rankGroup_step_le`. The proposed aggregation is exact and has zero
bill impact.

## Polynomial identity

Fix one shape and entrant count m. For a corner p and a mask t, let
C(p,t), F(p,t), and S_i(p,t) be, respectively, the center, free,
and four marked trinomials returned by `slotPolysCorner`. Each tuple
(c10,c01,c00) denotes c10 X + c01 Y + c00. Use zVal = 1 for the
total branch and zVal = `uBase` for the shifted branch.

Set B_0 = F^m. When marked bases are needed, set B_(i+1) to
F^(m-1) * S_i for i = 0,...,3. The marked case has m ≥ 1. For
a fixed k in the slice, the existing `accumStep` gives these
two polynomials per basis after summing all corners:

```text
total_i(k) = sum_p cs(p) * C(p,0)^k * B_i(p,0)
shift_i(k) = sum_(p,t) cf(p) * maskSign(t) *
               active_(k,m)(C(p,t)^k * B_i(p,t)).
```

Here the allowed masks are exactly the existing slice masks.
The linear projection active_(k,m) is zero at k=0. At k>0
it keeps the coefficients of X^a Y^b with a+b < k+m.
The formulas follow by induction on the tower exponent and
the fold over corners. The coefficient index `16*a+b` is
injective here because a+b is at most k+m ≤ 8.

A signature for the total or shifted branch consists of the
two trinomial tuples C and F and, only in the marked case,
the four tuples S_i. Form one signed integer weight for each
signature. For the total branch sum the cs weights of corners
with that signature. For the shifted branch sum cf * maskSign
over corner-mask pairs with that signature. The total and
shifted dictionaries are separate because their zVal and
weights differ.

For a fixed signature, k and basis i, every polynomial inside
that group's sum is identical. By distributivity, a group's
sum is its signed weight times one copy of C^k * B_i.
The shifted projection depends on k and m and is linear, so
it can be applied to each grouped product or after the sum.
This permits exact cancellation of a signed group with weight
zero even when its original corner-mask pairs have different
masks. It also permits reuse of one powers table across all k
for that signature. Evaluate the signed sums in integers.

## Bridge to the rank comparison

The identity is coefficientwise in the exact existing basis
polynomials. To reuse `checkOneGroup` verbatim, emit the canonical
sorted sparse representation of each result. Prove that every
key has its computed coefficient and every emitted coefficient
is nonzero. Sorted unique representations then agree by list
induction. Alternatively the soundness bridge can read
coefficients directly at the existing keys.

Role reconstruction remains linear. The combined total and
shifted coefficients must be computed before `decodeOneAB`.
The base-2^224 digit extraction, the k=0 rule, validity of totals
and bins, and `mergeMaxPref` over raw roles two through five
must run on the final values. Signed corner chunks can have
negative intermediate coefficients, and the role maximum and
digit extraction do not distribute across chunks. The exact
grouping leaves these tests and the output pair conditioning
unchanged.

## Pilot cost and an import boundary

`Uniform2752FinalPProductRankSlicesAll` is the inbound provider
from `SecurityClose2752`. The existing rank provider constructs
strict cumulative cubes, emits corner pieces, and checks a
sequence of packed corner-accumulator checkpoints. The pilot
would build cumulative cubes and signature weights from
`shapeWord` and `shapeRadix`, verifying the same adjacent
finite differences as `Gen.cornersAt`. A supplied signature
directory needs an exact merge check against those corner-mask
contributions. It cannot replace that calculation by a trusted
count.

Use (shape 1, entrant count 4) to exercise eight masks and one
basis, then (shape 5, entrant count 4) to exercise all five
bases. Record the number of input corner-mask records and
distinct nonzero signatures, maximum signed weight size,
and cost of signature construction. For each nonzero signature
the center tower needs at most eight multiplications by C,
with at most 45 monomials per polynomial at degree eight.
The entrant and marked polynomials are built once per signature.
Chunk sizes should include the cumulative cube and dictionary
work. Both can dominate the contraction when there is little
signature reuse.

The exact incoming-edge cut on the pinned source graph exposes
261 modules and 1,948,354 raw bytes. That is a gross allowance
for replacing the rank-slice provider. Source left reachable
through the dictionary proof or another route remains in the
price. No incremental packed credit follows from the identity.
[Rank-slice import cut](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8295929901)

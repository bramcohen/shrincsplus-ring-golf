# Project unmarked rows before checking the power sums

W19.38 addresses the arithmetic behind Alias29Eval at 315d20a4c.
It does not claim any source credit for generating literals.
W21.51 concerns that separate operation. Use code_eq in
Alias29FastValue to pass from the two nonnegative rpSum
expressions to the single signed value with v=base^12 and
f=multi b. The signs below are essential.

## Projection lemma

For fixed b,s,m let W be the triple of central, front and back
values at a grid point. For each of the eight possible sets of
positive exponents replace inactive coordinates of W by one.
The following is a transcription target for grouping by the
resulting triple. The lemma uses arbitrary point and key types
so it can also serve signed marked rows.

```lean
theorem project_sum {ι κ : Type} [DecidableEq κ]
    (S : Finset ι) (key : ι → κ) (d : ι → ℤ) (w : κ → ℤ) :
    (∑ i ∈ S, d i * w (key i)) =
    ∑ t ∈ S.image key,
      (∑ i ∈ S, if key i = t then d i else 0) * w t
```

Distribute each multiplication on the right over the inner
sum. Exchange the two finite sums. For fixed i in S only
t=key i contributes, and this t belongs to the image. Its
contribution is the original summand. There is no positivity
requirement on d and no multiplicity factor on the image.

For a query k,a,c take w to be the cast of the product of the
three powers. On inactive coordinates u^0=1^0 including u=0.
On active coordinates zero annihilates the product, so omit
any projected triple containing zero. Apply project_sum to
the remaining terms with d=quickDiff b (multi b) and finally
omit groups whose signed coefficient is zero. The result is
valid for every query with that same set of active coordinates.
Build the table once per (b,s,m,active set). Reuse across
positive exponents, without assuming that different sets of
active coordinates have the same zero tests.

## Checking plan

Use the four-dimensional range sums after code_eq and the
total-to-sum conversion of ReaderMarkSupport2752. Prove a
shared list of differences correct once per b, with the
pointwise interface of ReaderMarkSparse2752 specialized to
multi b. Use the actual signed differences. The 16-corner
alphabet shortcut for id does not apply to this nonlinear
function. To avoid a quadratic scan per key, maintain a list
of key and signed increment pairs. Sort once by key and check
the permutation. Merge adjacent equal keys by addition and
remove zero totals. The permutation preserves the sum by
commutativity, and every merge preserves it by distributivity.
Sortedness improves compression but is unnecessary for
soundness. Reuse this proof for each exponent query.

The pilot uses W21's prefix counter construction. Encode each
linear form as u+vB at B=2^136. Both coefficients are below
B since the sum of multipliers is at most 128 and each count
at most 2025. Thus equality of encoded keys implies equality
of the two coefficients by quotient and remainder. Expand
to u+vB^12 before taking powers. The inactive sentinel one
decodes to one and encoded zero decodes to zero. This checks
the projection with ordinary powers at the original large
radix, independently of delayed shifting in W21.51.

## Pilot and price

Run scripts/ReaderEvalProjection2752.py with the S sizes.tsv
manifest of SHA256
430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13.
All 396 unmarked queries agreed with both CachedRows and the
Eval right sides. The ordered answer transcript has SHA256
b9f998480eba5f429567ef01cfedde44bd667dc2691d174a7dd2ee639dbcda19.

Across the 28 tables, 139716 input entries become 63594 stored
entries after projection, filtering and signed grouping.
Across all queries, 2003760 nonzero difference visits would
require 1261004 products after the active zero test alone.
Projection reduces this to 993020 products, saving 267984 more.
These are arithmetic counts only. Table creation, permutation
proofs and kernel sharing require measurement. Budget +23000 B
for shared proofs, code and applications, 0 μG and zero CPU
credit until measured. Risk is high. Pilot one group before
scaling, and keep the original code comparisons if sorting
and conversion dominate. No credit for eliminating any of the
marked queries, literal storage or diagnostic lines.

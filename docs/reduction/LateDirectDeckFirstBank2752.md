# RP-2. Use the checked rate banks in deck-first evaluation

The shorter grade contraction can use the existing checked
rate banks. This leaves exact `Direct.rate` on the proof
side and uses sparse upper numerators on the evaluation
side. The bank and its certification are retained inputs.

## Fine grades and opening coverage

For b ≥ 1 every admitted low grade has `k+e+l ≤ 10`,
which is the short-family case of `Lookup.eligible`.
For b = 0 the origin's continuation has no positive
new-arrival grade: the ordinary rate is zero and the
origin has empty cohorts. Its d=0 row has input bit false
and k ≤ 28, which is the opening case of the same test.

At a fixed split, let `K'_c` be `Bank.read` from the two
fine lanes, already grouped as tag zero and raised tag
two. `Lookup.certified` gives the `Bank.check` facts.
`Lookup.product_le` then bounds the exact deck dot by
`Σ_c K'_c X_c`. This uses `next_same` to identify the two
raised tags. The `Bank.read` definition has zero outside
its declared interval. A certified zero implies that the
corresponding exact nonnegative coefficient is zero.
Those positions can be omitted from the numerical
contraction and from its positive-successor coverage.
An in-range code can also decode to zero, subject to the
same certification. This argument needs the certificate
at the concrete family and split before any such pruning.

Use these upper deck dots as `T_e` in the deck-first
factorization. Its second dot uses the exact nonnegative
cohort coefficients and hence supplies an upper bound
on the original grade. The normalization and final
quotient comparison are unchanged. When using these
upper bank values the grade equality is to the evaluation
with `Lookup.product`; the comparison with the installed
physical deck is one-sided.

## Existing pooled and middle choices

The high continuation can retain `Lookup.pool_le` and
its checked binomial blend. It uses the same positive
tail cut and works against the same next-page upper
values. Its pooled certificate is a separate premise
from the short fine bank.

For grades with `6 ≤ j ≤ 10`, the existing middle route
also gives an upper expression. It uses diagonal rate
domination and the checked pooled blend. To apply it to
a single grade, mask every other grade to zero in the
positive schedule. The required reset comparison is
exactly the termwise condition on the corresponding
depth-one successors in `Middle.pooled_bound` and
`Middle.detail_le`. For a sparse table, prove it for
the original looked-up keys with `Matches` or directly
check the reset envelope. The fine-bank bound works
without this reset comparison.

A checker can choose either established upper expression
at each middle grade. The proof sums the chosen normalized
grade contributions using the same positive cut.
This permits keeping the cheap middle blend where it
passes and choosing the finer deck-first upper where the
original cap needs it. Retain the original invoice
comparison and check the original root numerator with
the resulting page values. Neither the use of upper
bank data nor the ability to mix the routes proves a
numerical margin in advance.

The candidate shares `LateDirectBankVerified` and its
existing fine and pooled sources. It therefore claims
only the exposed page-provider cut, with no bank bytes
credited. A future paired kernel comparison would need
to count the certified nonzero positions and keep the
exact same root, since the existing structural product
counts use all potential positions.

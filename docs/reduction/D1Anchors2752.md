# D1 moment estimates from date 9 through date 28

## Scope

For each of the 60 pairs of width and date, replay the anchor loads
in [the existing plan](../../src/Uniform2754IncompleteD1AnchorPlan.lean).
There are 129 runs. The class caps from each run serve every applicable
load and degree. A separate replay at each load would require 1,500
runs before sharing. Only the interpolation and a polynomial of degree
at most 28 need to be computed at all 1,500 cells.

The point of this estimate is to replace the historical moment
multiplier with the actual dates, rank prices and proposed anchor
words. It checks the inputs for the numerical inequalities in
[MomentFields](../../src/Uniform2754IncompleteD1MomentFields.lean).
A Python replay cannot establish the Lean anchor inequalities.

## Collecting the seed rows

Write t for the charged date, j = t−1, u = 16,32,64 for the width
and b for an anchor load. Start the existing date-four recurrence
with all nonzero seed entries. The initial count is part of the key,
so different initial counts give distinct rows. At every step add
the contributions to a common destination before rounding. This is
the order used in packedAnchor's dateRows. One upward rounding of a
sum can be smaller than separate upward roundings of its summands,
so comparing with separately rounded slices is only a diagnostic.

For the active dates and b ≤ 28 the fold is ungrouped at the reset.
It sets the count to the center count plus twice the pending bit,
and the group to 7. The reset date is the start of the last
four-date block minus 12 if j modulo 4 is 0 or 1, and minus 8
otherwise, floored at zero. A zero reset date already uses group 7
in the seed. Rank digits use 48 fractional bits. Rounding after
each grouped step shifts by 128 bits, plus 48 at a closing date.

The terminal class has count c and height h ≤ min(c,3). Let
x(b,c,h) be the ceiling of its total divided by b!. The proposed
price is x/2²⁵⁶. A missing class has numerator zero.

## Interpolation and moment digits

Set B(q,c) = ((u−1)/u)^q q!/(q−c)!. At target load q let r be
the least anchor at least q and l the greatest anchor below q,
using zero when absent. Form y(b) = x(b,c,h)/B(b,c). For l > 0
and c ≤ l, set

    Y = ((r−q) y(l) + (q−l) y(r)) / (r−l).

Otherwise use Y = y(r). This is exactly selectedPrice with the
common 2²⁵⁶ divisor removed and the final factor B(q,c) pending.
Thus K(c,h) = ceil(2⁶⁴ B(q,c) Y) satisfies the class inequality
at scale 2³²⁰.

For each q = 4…28 form

    P(X) = Σ K(c,h) (1+8X)^h (1+2X)^(c−h) (1+X)^(q−c).

The sum of the coefficients is at most 9^q Σ K. The replay checks
the stronger room inequality with 1 + Σ K against 2⁶⁴⁰. Evaluating
at 2⁶⁴⁰ therefore recovers each coefficient in one digit.

Use n = 2^max(t,11) and

    S = max(1/2048, (floor((un+2048)/2049)−floor(n/2049)) / (n(u−1))).

This is rateScale at the charged date, including the floor at 11.
Let A be the existing single-moment amplitude times the pooled load
numerator. In order d = 0,…,q, append the 352-bit digit

    ceil(d! [Xᵈ]P(X) S^d A / 2³²⁰).

This places degree d at index q−d. All interpolation, degree scales
and final roundings are rational or integer calculations.

## Replay

Run `python3 -I -B docs/reduction/scripts/d1_anchors_2752.py`.
For a shorter run append dates such as `9 10`. The full run checks
two SHA-256 digests. It visits widths and dates in increasing order.
For each date it visits 28 then the extra anchors in plan order,
recording positive class entries in ascending (c,h) order as
`u j b c h x`. The second stream records `u j q word` in ascending
load order. Fields are space separated, decimal except for the
lowercase hexadecimal word without a prefix, and each record ends
with an LF. The full check covers 9,134 positive class entries and
25,500 moment digits.

Run `python3 -I -B docs/reduction/scripts/test_d1_anchors_2752.py`
for the small regression tests. At width 16, load 4 and date 9,
pooling before rounding saves one unit in the final integer sum.
A second test checks that pooling just one nonzero initial count
reproduces the original slice, including the center index filter.

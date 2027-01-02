# RP-2. Coverage needed by a shared interval envelope

A table of maxima of the existing certified
endpoint charges can price an interval proposal.
To replace the intervening certificates, the
checker must still imply the local recurrence
bounds at every interior degree. This note gives
a sufficient condition and two obstructions to
simpler endpoint arguments.

## Recurrence comparison across degrees

For a degree n, use the positive-sum and exact
quotient comparison of LateDirectQuotientEnvelope2752.
Write xₙ(i) for the normalized value on state i.
Order the states by reverse page number, with
strictly earlier indices for the continuation
terms of an affine choice. Define a map πₙ
from its covered states into the finite
states of one common upper envelope U.

For every original choice at i, take its
constant in the common price units and push
its weighted list through πₙ. Combine weights
when two original terms map to the same state.
Assume the resulting constant is bounded by
the constant of a single common choice at πₙ(i).
For every destination, assume the grouped
weight is bounded by the corresponding common
weight of that same choice. All weights and
envelope values are nonnegative. A term outside
the map needs a proved contribution included
in the constant. Every positive continuation
term must go to an earlier common state.

The local induction hypothesis gives the
original continuation bound by U at its
destination. Since all weights are nonnegative,
the pushforward sum bounds the original sum.
Nonnegativity of U then allows the grouped
weights to be replaced by the common weights.
The row check bounds that one common choice by
U at πₙ(i). This gives the original inequality.
The terminal case has an empty continuation
list. Any zero case follows from U ≥ 0.
Induction on the common state order proves
the comparison for the full finite interval.

The root has separate weights from the
original binomial sum and a degree-specific
scale. It must use its exact weights or prove
a one-sided comparison for its normalized
grouped weights. The page argument does not
carry the root weights automatically. The
normalized aggregate must still pass the
same final bound. Any permitted internal
ledger headroom is shared across proposals.

## Two obstructions

Positivity by itself does not imply endpoint
control. The coefficient of t in
(3/5 + t)^n is n·(3/5)^(n−1). At n = 1, 2, 3
the values are 1, 6/5, and 27/25. Thus the two
endpoints fail to upper bound the interior
even though the polynomials have positive
coefficients. A factorization that preserves
the ordering of the normalized weights, or
explicit uniform coefficient bounds, is needed.

The identity state map over n also fails to
commute with the existing shift operation.
Take an age-two source with (k,x,y,z) = (0,3,3,0)
and tags (2,2,0), at n = 7 and n = 8. A low
index e+l = 4 gives j = 4. The rate list has at
least four entries and j+x ≤ n at both degrees.
The depth-one branch applies since j+x+y = 10.
The uncapped last count is up4(x+y) = 8, so the
cap min(n−j,8) gives 3 and 4 at the two degrees.
Both last counts belong to their shaped supports.
The next state still differs. A common
envelope can encode the remaining-cap branch
as a separate argument, or aggregate both
destinations using the proved domination
condition. Treating the rank index or the
uncapped count as the destination would
leave an uncovered continuation.

These conditions make the interval route
testable at the recurrence boundary. They
give no size credit until the replacement
can supply the original verified result and
the old interior degree suppliers leave the
declaration closure.

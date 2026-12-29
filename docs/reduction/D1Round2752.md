# Integer interpolation checks for D1 at 2,752

The date-dependent moment supplier uses selectedPrice to cover a
class of count c at load q by neighboring loads. The anchor costs
are proposed as integers x(b) in units of 2⁻²⁵⁶. This note gives an
integer check for the round field of MomentFields at scale 2³²⁰.

A common cap over all loads would discard the falling factorial
q!/(q−c)! in the bound. It is enough to retain one pair of indices
(l,r) per load and to compute the scale factors at those two indices
and at q. These depend only on width, count and load. In particular
a single pair works at all four heights.

For width u > 1 write

    D(b) = (u−1)^b · b!/(b−c)!,     N(b) = u^b x(b).

Only evaluate D(b) in denominators for b ≥ c. Thus D(b) is
positive there. D(b)/u^b is exactly basis u b c. The normalized
price at b is N(b)/(D(b)·2²⁵⁶).

Use the existing bracket function with l ≤ q ≤ r. When l > 0,
c ≤ l and l < r take

    A = (r−q) N(l) D(r) + (q−l) N(r) D(l),
    B = (r−l) D(l) D(r).

In every other case use A = N(r), B = D(r). Substitution into the
linear interpolation gives A/(B·2²⁵⁶) for the normalized price.
Multiplying by the basis at q and then the requested scale gives

    selectedPrice · 2³²⁰ = 2⁶⁴ D(q) A / (u^q B).

Therefore a proposed integer K suffices if 2⁶⁴ D(q) A ≤ K u^q B.
This is a single integer comparison, with no need for reduced
fractions. Exact ceilings lose less than 2⁻³²⁰ per class. There are
at most 110 classes, so the extra unweighted charge per cell is
strictly below 110·2⁻³²⁰.

Run `python3 -I -B docs/reduction/scripts/d1_round_2752.py`. The test
uses synthetic anchor prices at every bracket from the actual plan.
It verifies the two adjacent integer inequalities against the rational
ceiling for all 34,425 width, date, load and count combinations.

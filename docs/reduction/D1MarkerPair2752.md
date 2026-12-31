# D1 grouped forest coefficients at 2,752

## Scope and alternatives

The goal is an upper bound on the sum of marker charges over the
heights of a forest. A single comparison route can be used throughout
that sum. The minimum over routes at each height can only reduce the
charge. Each route has nonnegative rates independent of height.
Consequently one may interchange the degree and height sums and apply
[the grouped bound](../../src/Uniform2754IncompleteD1GroupedNodes.lean)
to each degree. This costs a factor 1/τ, where τ = 1 − 2⁻⁶⁴.

For a summed term with q = 4…28, t = 2…28 and any of the three
widths, the explicit switch and the live count condition imply
1 ≤ L ≤ 6 and L < c ≤ q. Intersect this set with L ≤ gapLimit q (t+11).
It contains 3,888 triples (q,t,L) before the travel test. Use

    h = min(35−t, 10−ceil(log₂ L)),
    g = gapLimit q (t+11+h).

There are 179 distinct (L,h,g). For each one, use the largest q
in its preimage as the count cap C. For a marker word outside the
summed interval simply return the exact marker. This distinction
matters because MarkerWords itself has no gap restriction.

Replacing every mark by its value at exponent 8 would give a very
loose bound. Instead we can derive the two middle nodes of the
interpolation from the two outer ones. The count dependence remains
important, so the computation retains each coefficient through C.

## Two midpoint inequalities

Let Vₑ be the degree r coefficient at count c from wholeNode at
exponent e. Write Wₑ for an upper bound, all quantities nonnegative.
It suffices to check V₄ ≤ W₄ and V₈ ≤ W₈ directly, and check

    W₄ W₈ ≤ (τʳ W₆)²,     W₆ W₈ ≤ (τʳ W₇)².

Indeed, at each depth i the base B = 2ⁱ−1 is either zero or ≥ 1.
If Uₑ is the upward eighth root of Bᵉ on the 64-bit grid, then
τ U₆ ≤ (B⁶)^(1/8). Squaring gives (τ U₆)² ≤ U₄ U₈.
The same argument applies to 7 between 6 and 8.
Forest.replayBetween lifts each inequality to the replay. Homogeneity
in degree r gives the factor τʳ. Comparing the nonnegative squares
first bounds V₆ and then V₇. The existing ThreeNodes.chordBound
performs the second step and the final monotonicity comparison.
No division by a coefficient is needed, including when a row is zero.

## A bounded integer recurrence

Use e = 4 with K = 8, or e = 8 with K = 0. At depth i < h put

    fᵢ = ceil(2^K ((2^i−1)^e)^(1/8)).

For e = 4 use an integer square root of the scaled base, rounding
up. For e = 8 the price is integral. Both grid values dominate the
corresponding 64-bit prices because their grids are nested. Read
each result with divisor 2^(Kr).

Put N = L·2^h and let g denote this key's gap. At each depth i
use u = 2^(h−i−1), x = 0…L·2^i, and the arc

    (a,b) = (max(0,(2x−1)u), min(N,(2x+1)u)).

For a state (l,y) with previous threshold l and right endpoint y
let P(l,y) be the polynomial in count X and degree Y. If y+g ≥ N
it is 1. Otherwise use

    P(l,y) = X Σ (1+fᵢ Y) P(y+g,b)

over arcs with l < a ≤ y+g and y < b, discarding X degrees
above C. This is the recurrence of Forest.replay coefficient by
coefficient. The answer is P(−1,0). The strict inequality on b
allows a descending pass over y.

At most h arcs can contain y in [a,b), one at each depth.
Every a > y is a positive odd multiple of u, so its valuation
determines the depth and then x. There are at most g such arcs.
This proves a bound of h+g on the number of summands per state.
Putting Y = 1 therefore bounds the sum of row c by

    ((h+g) (1 + 512·2^K))^c.

Choose w equal to C times (bitlength(h+g) + 10 + K), rounded
up to a multiple of eight and increased by eight. The displayed
bound is strictly below 2^w. Set Y = 2^w and X = Y^(C+1).
Every coefficient fits one digit. Before the multiplication by X
only child counts up to C−1 are needed, hence each retained Y
degree is at most C. A term of child count C crossing a row
boundary can only enter the discarded part. Reducing the sum
modulo X^C before the X shift implements truncation.

## Storage during the pass

At y > 0 there is an incoming arc ending at y. If y < N,
its depth is determined by the low bit v = y & (−y). Its
left endpoint is max(0,y−2v). An incoming move from z has
threshold l = z+g ≥ max(g,y−2v). Thus only starting points
a > max(g,y−2v) need to be scanned. Skip positive y divisible
by 2^h, which cannot be inner right endpoints. At y = 0 scan
all a down to zero. For each y accumulate the nonzero suffix sums
in order of decreasing a. A child query reads the last sum with
a strictly above the threshold, or zero if there is none. Equal
a are consumed together by the strict comparison.

The incoming arc to b < N has unique start a. The last possible
parent in this decreasing scan occurs at y = max(0,a−g).
After that row the child can be discarded. This bounds the number
of simultaneously retained rows by the active arcs crossing the
current sweep, without storing the entire triangle of states.

## Passing the bound to a marker word

For fixed q,t,L,c choose a single route code b and a vector of
rate bounds Rᵣ for its decoded route. Let Wᵣ be the four nodes above
at degree r, and Zᵣ any upper bound for their chord. Then

    τ marker ≤ Σᵣ rateᵣ chord(Wᵣ) ≤ Σᵣ Rᵣ Zᵣ.

The first inequality follows by the grouped bound and the second
by nonnegativity. Check the last sum against τ times the proposed
marker. The displayed bound needs no height-specific price words.
The schedule for this comparison may choose b separately for each
length and count. The minimizing route of D1Routes2752 then inherits
the bound by marker_le.

## Reproduction

Run `python3 -I -B docs/reduction/scripts/d1_marker_pair_2752.py`.
The script compares the packed result with direct recursion for lengths
1…6, heights 1…5, gaps below both 6 and the width, and cap 6. It then
regenerates 358 packed polynomials. The 83,562 coefficient slots with
positive count and degree at most count take 5,927,004 nonzero child
updates. Each polynomial is encoded as minimal little-endian bytes.
The digest covers the geometry, count cap, exponent, digit width and
SHA-256 of each result, sorted by geometry then exponent.

This tests the recurrence and data volume. The Lean lemmas reduce a
marker bound to endpoint, midpoint, rate, chord and total inequalities.
Checking the numerical instances in Lean remains a separate step.

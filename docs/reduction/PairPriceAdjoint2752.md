# A weighted bound for the actual interior recurrence

Follow-up to PairPriceDyadic2752. This targets a possible replacement
for per-case evaluation. The tradeoff is that the method needs proved
bounds on differences. It is not a claim that such bounds are cheap.

## Two independent selections

In Uniform2752InteriorBandValue.advRow write L and R for the two
children's total channels and l and r for their over-limit channels.
Even with 0 ≤ l ≤ L and 0 ≤ r ≤ R, choosing a single child for both
maxima is unsound. Take (L,l) = (2,0) and (R,r) = (1,1), with
t = 1 and other coefficients zero. The result is (2,1), neither
child. Likewise replacing a sum of maxima by the maximum of sums
fails on the two pairs (1,0) and (0,1), giving 2 versus 1.
These are local arithmetic counterexamples. No reachability in the
installed data is asserted.

## A sufficient local inequality

For an incoming nonnegative row price (u,v), distribute the dot
product over the entries. One entry contributes exactly

    A L + B R + C max(L,R) + D l + E r + F max(l,r)

where

    A = u a + (u+v) x         B = u b + (u+v) y
    C = u t + (u+v) z         D = v a
    E = v b                   F = v t.

In particular the z cost of new paths pays the total maximum even
in the over-limit channel. Suppose -p ≤ L-R ≤ q for p,q ≥ 0.
For p+q positive use

    max(L,R) ≤ (q L + p R + p q)/(p+q).

Subtract L to leave p(q-(L-R))/(p+q), or subtract R to leave
q(p+(L-R))/(p+q). Both are nonnegative. If p=q=0, use L directly.
Apply this separately to l-r with parameters p',q'. Each maximum
now adds only two nonnegative child prices and an intercept. An
ordered pair has one parameter zero, making its bound exact. If
neither sign is known, the worst local excess for the total channel
is C p q/(p+q), reached at equality of the children. The analogous
term for the other channel uses F. Proving the difference bounds on
the actual children is a necessary input.

## Composition through eleven blocks

Form a weighted sum of output coordinates plus a rational constant.
At every substitution maintain

    original weighted outputs ≤ constant + current weighted inputs.

Initially take the three coefficients C(k,q) of PairPriceDyadic2752
times the applicable initial binomial weights, charging only the
second projection as in value. Use the actual truncated zip. If a
case returns none, its getD 0 price is zero. This observation is
only about the numeric kernel. It cannot discharge the physical
requirement for successful evaluation.

Traverse the operations in reverse of evaluation, from block 0 to
block 10. With positive integer divisor d, a price w on cdiv n d
passes w/d to n and adds w(d-1)/d to the constant. This follows
from the floor inequality. The worst local excess is the same
constant. Rounding cannot simply move outside a sum, as two
ceilings of 1/2 add to 2. At a first block d = den * front. Send
each mixRow price back to every contributing occurrence multiplied
by its mix coefficient, using zero for absent indices. At other
blocks d = den and each change vector has its own rounded price.
A change that passes through a plain operation uses that change's
input flags. A newly emitted local operation uses the plain input
flags. Use the original first matching lookup, right-child fallback
to the left, and zero for absent coordinates. Add prices when two
references have the same actual input. Do not combine duplicate
flag entries by label before resolving the lookup.

Apply the local inequality above at every priced entry. Every
substitution has nonnegative coefficients, proving the invariant by
induction. Finish with the two terminal vectors at flags 0 and 4.
A rational upper bound on this final expression by B(q) proves the
second premise of PairPriceDyadic2752. Prices can be shared across
cases only after identifying the referenced input or proving a
common upper bound. An alternative implementation retains both
possible selectors at an ambiguous maximum and checks each branch.
This removes the interval premise at the cost of possible exponential
growth.

## Decision test

The old aggregate price and the 513/512 coefficient allowance leave

    (512 * 572283269120 - 513 * 257 * 2220768243) / (512 * 257)
    = 220727864077 / 131584

ticks of sufficient slack for all additional error. Divide the
weighted local excesses by 2^251 before comparing to that quantity.
Budget rounding to natural B(q) must also fit. A direct check against
the final target needs no separate error estimate.

The reverse pass is linear in priced matrix entries and actual mix
occurrences for fixed intervals. It also needs the interval proof
and control of rational numerator growth through eleven divisions.
If interval proofs re-evaluate both full child vectors, the original
cost returns. No extra bytes beyond the scalar route should be
credited without demonstrating a smaller independent interval
supplier and removing the original evaluators. The physical ledger
and live checks remain required. The intended price is +0 μG at the
same final target.

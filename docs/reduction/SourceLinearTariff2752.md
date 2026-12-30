# Removing all inner Walk tariff divisions

This is a paper reduction on the parent of this note, using
[SourceFinalCheck](../../src/SourceFinalCheck2752.lean) and
[SourceTariffIndex](../../src/SourceTariffIndex2752.lean). It gives a
one-sided test with a quantified loss. The 95 closed comparisons are
still open. The cost calculation below rules out one dense implementation.

## One linear replacement

Write G = 10⁶·2³²⁰ and M = 2^(500+95q) (1020·32400²)^79. Both are positive.
At each valid call replace `tariffCeil q D n` by the natural

    J(D,n) = G D! n + (M−1).

Keep the original support tests and all earlier ticket ceilings, late
limits, maxima and subtractions. Let U be the original width numerator
and V the numerator using J without division. Write Z for the same
numerator using the constant one tariff, with the same support tests.
These three runs use identical prefix masses. Then

    M U ≤ V ≤ M U + (M−1) Z.

Indeed M floor(J/M) ≤ J ≤ M floor(J/M)+M−1. The two levels of hot and
cold sums, lastMask, lastRow, admissions and score are positive linear
maps of this callback. All differences in the two hot lanes and the
mask projections occur before this callback. Apply the inequalities
termwise and distribute M. This also works on empty sums. Thus the
sufficient comparison is V ≤ M firstLimit, separately for each width.
For a protected single score, pack these three V using the new limits
M firstLimit in SourceTriple2752. Keep the original direct zeroNat
comparison. In particular rounding the total up once without the bias
would be unsound, as two summands with numerator 1 and divisor 2 show.

## A bound on the price of the bias

Here are explicit sufficient input checks for estimating the error.
Use the WalkBill stage units, valid tagged windows, q ≤ 28, and suppose
each starting prescription is at most 2^192 and the width weight in
micro-units at most 2^127. Alternatively the argument above needs
neither input check. In the estimate one can replace 2^127 and the
bound on total starting mass below by actual values.

Normalize each step by D^q · 8 · (16R)^(q+1), where here D is the stage
denominator and R the book radix. The last stage also divides by G.
For n entrants the sum of admission weights divided by D^n is at most
choose(28,n)(8/2048)^n. Set both entrant variables equal to X and
bound each normalized linear coefficient by 8/2048, including the
age-two badge 4 that permits both modes. There are at most q factors.
The zero-age tag reset matters for this count.

In PairLite.freeAt at survivor variable 1 and open thresholds the
center is 16R and each offer is at most 64R by the four offer formulas.
A low or high sum is thus at most 8·16R. A reserved position uses up
two entrants and contributes at most 128R·80R = 40(16R)². An unreserved
position contributes 2. The product of the two falling factorials is
at most n falling 2r, where r positions are reserved, by forgetting
the requirement on the two classes. Closed output projections are
bounded by freeAt because they are nonnegative summands of natTotal.
For a fixed mask the sum of all four tag portions is at most eight
times the larger open value, since the thin price is bounded by the
full one. The leading R and the four unreserved factors cancel the
extra 16R after normalization by 8. Thus for each output bit, after
summing over reservation masks and all survivor counts, a bound is

    B(n) = sum_{0≤r≤min(4,n/2)} choose(4,r) (n falling 2r) 20^r 8^(n−2r).

The exponent 20^r accounts for replacing the unreserved factor 2.
For the last stage there are 32 pairs (d,m) with bit d set. Each has
one due word and multiplier at most 4 on the sum of two prices. Hence
the bounds for one ordinary and one final step before hot and cold
coefficients are 2S and 32S respectively, where

    S = sum_n choose(28,n) (1/256)^n B(n)
      = sum_{r=0}^4 choose(4,r) (28 falling 2r)
          (20/256²)^r (33/32)^(28−2r) < 6.

The identity follows by cancelling factorials and applying the
binomial theorem. The last comparison uses five rational terms
(S ≈ 5.05831).

For each fixed flag choice the hot quiet and full-minus-quiet masses
sum to the full mass. Bound the separate maxima by sums over flags.
There are at most 4·16 combined flags. In the combined product at
(1,1) the ordinary factors are at most 5. At most three flagged
factors can be charged at 9 and three at 17. The degree is at most 28,
so 64·5^22·(9·17)^3 suffices. For the starts, at each stage there are
at most 8 choose(32,4) bit-tagged states by stars and bars. Over seven
starts the resulting extra price in micro-units per width is at most

    2^127 · 7 · 8 choose(32,4) · 12^6 · 192 · 64 · 5^22 · (9·17)^3 / G
    < 5.1 · 10^(−26).

This is a scale estimate conditional on the two input checks, not a
comparison with a tick margin. The actual sufficient test uses V.

## Contract a whole panel before reading any digits

Fix q,d,m,r,b,s and a state after admission with A = x ≤ b, s+b ≤ q.
Put a=q−b−s, B=b−A, P=min(25,b), T=min(25,A), C=2048+X, H=2048+8X.
Use indeterminates U for p, Y for D, W for y. Form

    Cold = sum_{i+j≤B} cold(i,j) C^(B−i−j) U^i Y^j
    Hot  = sum_{t+k≤A,ε} hot(ε,t,k) H^(A−t−k) U^t Y^k W^y

with y=t if quiet, otherwise t−1 truncated at zero. Omit i>P and
t>T. For each rear mask v partition p=0,…,P by
late(limitAt(q,s,p),v). Outside v=4,8 there is a single class.
For class I choose p₀ in I and form

    Bv = sum_{D≤b} D! ticketPoly(D,a,ticketsAt(…,p₀,D),v) Y^(b−D)
    Rv = sum_{p in I, y≤T}
         rankPoly(q,s+p,ranksAt(Tables,s,p,y),basePrice,v) U^(P−p) W^(T−y).

In Bv the ticket is independent of p in its class at this v by
RetainFactored2752.lean. The coefficient of X^q U^P Y^b W^T in
Cold Hot times the sum of Bv Rv over masks and classes is precisely
the sum of D! n with hot and cold weights. Indeed the three matching
conditions force p=i+t, D=j+k, y as in Hot. This gives p+D≤b and
L=b−p−D. The powers on C,H are L−z,z for z=A−t−k. The coefficient
at X^q is now tariffIndex since D+a+L+s+p=q. Multiply by G. Add
M−1 times the sum of all hot and cold weight products with i+t≤P.
This last count is the dot of row sums with prefix sums, without any
ticket or mask loop. It is added once per lane panel.

A mixed radix read can use strides 1, T+1, (T+1)(b+1),
(T+1)(b+1)(P+1) in order W,Y,U,X. Each of the first three target
digits is the maximum single-side index. Each combined exponent is
between zero and twice its target, so congruence with that target
implies equality. For U this uses i+t≤b but i+t may exceed P if b>25.
In all cases i+t≤28. When b>25, enlarge the U radix to b+1, so
the combined exponent is at most P+b and the same argument applies.
Use an integer coefficient radix exceeding the full evaluation at
ones. No modular wrap at X is permitted.

## Cost decision before transcription

For a single family of panels, before the d,m,r choices, count A tags
as one when A=0 and four otherwise. Sum over q=6,…,28, c=0,…,q,
s=0,…,c, b=q−c, A=0,…,b. This gives 130019 panels. The expanded
(i,t,j,k) loop has 120321099 terms per quiet mode. Counting only
(i,t) gives 5268015. The dense word uses at least

    sum_{panels} (q+1)(P+1)(b+1)(T+1) = 6252790969

digit positions already in this one family. These counts follow by
summing (B−i+1)(A−t+1) or 1 over i≤min(B,25), t≤min(A,25−i).
At the unrelated packed comparison throughput of 332108 lanes/s
from SourceLean this last count corresponds to 5.23 hours before
additional families. This is a planning proxy, not a lower bound
on kernel time. Even a single q=b=A=28 word at 6000 bits per
digit needs about 454 MiB through the target, before intermediates.
Estimated new source for the linear inequality, coefficient
contraction and packing is 40–90 kB, excluding old imports. The dense
plan has no credible 30-minute budget. Retain the linear inequality
for sparse or analytic contractions. No Lean run is proposed for this
dense layout.

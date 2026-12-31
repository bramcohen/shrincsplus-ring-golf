# Carry bound for shared direct products

Use [DirectRearShare](DirectRearShare2752.md) with the exact
input bounds in [GroupedPair §4](Uniform2754WorkerThreeGroupedPair2752.md)
and the approximations of [DirectFactorFees](DirectFactorFees2752.md).
Here is a sufficient stride, including partial products when
a complementary operand vanishes.

Take m≥0 bounding the front and rear rational factors strictly
by 2^m per coefficient, b₀=100+m, g=2b₀−64. Store both rounded
factors as integers scaled by 2^b₀. Their product needs no
further shift to represent a fee at scale 2^g, since the fee
itself has multiplier 2^64. Store the unit bias at 2^g.
Set W=494+g and X=2^W. Use ordinary coefficient mass for
forward polynomials and the maximum entry for reversed columns.
The desired invariants are

    mass P < X−1
    maxEntry v < X
    mass P · maxEntry v < X    for each action actually performed.

The product bound applies to every digit of the extended
multiplication, even those discarded by extraction. Indeed
each forward term encounters at most one column entry per digit.
The folding and action lemmas of [DirectCapPrice](DirectCapPrice2752.md)
then apply for any fixed J≥1. A reversed word is never folded
as a forward polynomial.

## Before pairing the sides

Write L+h+a=q−p with q≤28. One left polynomial has mass below
2^116·16^L by at most 29 coefficients below 2^111 and bases
of mass at most 16. The sum of the sixteen rear maximum entries
is below 2^115·16^h, since 16·7<128, each lane weight is below
2^33, each terminal tick below 2^75 and 8^c 16^(h−c)≤16^h.
This argument works even when the maxima occur at different
indices. Both bounds apply before any potentially zero factor.

Each rounded integer factor has mass below 2^(b₀+m+6) by
at most 29 coefficients of size below 2^(b₀+m+1).
The sum over s of the scale masses a↓s 48^(a−s) is at most
(12/5)·48^a by successive ratio ≤28/48. Thus the grouped
forward side and the scaled rear side for any one region are
bounded respectively by

    2^(126+4L+b₀+m)
    2^(123+4h+6a+b₀+m).

These include the 15 front masks and the rear application
before or after the scale. A further multiplier choose(p,d)
costs at most 28 bits once. Since b₀+m=g−36 and h+a≤28,
both bounds even with that multiplier are below 2^(W−1).
For an independent bias action the forward fee uses at most
29·2^g per s before scaling. Including scales, rear and the
15-mask sum still fits by the same bounds with g+5 in place
of b₀+m+6. Compute coarse empty with the same factor convention
and disjoint rear support. Do any rational coefficient formation
and upward rounding in ordinary integers before packing.

## Pairing and summing

For each fixed M,v and s, the total fee polynomial including
bias has at most p+s+1≤29 coefficients, each below or equal
to (2^94+2)·2^g by the original fee check and the two-tick
bound. Use the original bound on each applicable coarse fee
separately. Across s its scaled mass is therefore below
2^(101+g)·48^a since 3·29·(2^94+2)<2^101.

Expand each paired product bilinearly for this estimate.
Each digit is bounded by the sum of the same forward masses
times the corresponding rear maxima. The complete sum for fixed
q,K,j,b,p, including all regions, all d+w=p, binomial factors
and bias once, is below

    2^(116+115+101+4+g) · 16^(L+h) · 48^a
      ≤ 2^(336+g) · 48^28 < 2^(493+g).

Here 48^28<2^157. In particular all partial paired sums fit.
For a paired product before its binomial factor, that factor
is at least one. For an intermediate action followed by more
factors one must use the separate side bounds above until
both sides and scales have been incorporated. No division
by a potentially zero factor is involved.

Extract the digit before multiplying by the external choose(p+b,b),
which is independent of the inner split. Accumulate outside the word on denominator
2^(512+g) using the original nonnegative shifts 512−E.
The stride controls convolution only. This closes the conditional
carry argument and saves 18 bits versus 512+g. No additional
time, source or μG credit and no claim that all numerical inputs
have been checked.

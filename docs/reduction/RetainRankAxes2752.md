# Sharing the signed projections over four output bits

## Approach

Use the signed subset transform of SixEntry.mask_rows directly
in the exact integer calculation of PairLite.calcSum. In particular
keep the same order of evaluation of the scalar weight within a
point. The choice of output mask is made only after forming the
unoriented terms. Each bit then chooses a lower slice or the
difference of two slices. This allows the first levels of the
calculation to be shared by all masks. No signed intermediate is
converted to a natural until the original final conversion.

## Estimate

For a fixed charge independent of the output word, sixteen calls
to the original four loops visit 160,000 grid points before zero
tests. There are 1,187 positive input masses in the first book and
2,338 in the middle book. Across the sixteen masks they contribute
9,729 and 19,777 terms respectively after sign tests. At most 763
and 1,562 of the points have nonzero center at a positive evaluation
argument, so these smaller point counts suffice for positive k.
A shared array needs only one pass through the 10,000 grid points
and 32 subtractions on its sixteen totals. For the nested version
below, retaining both partial sums on each axis takes at most
1,000 + 200 + 40 + 8 subtractions. The counts assume shared
subexpressions and are independent of the cost of a single charge.

The script scripts/RetainRankAxes2752.py checks all sixteen signed
answers for 672 configurations. These use the two versions, each
of the first three starts and the middle start, 21 pairs E+L ≤ 5
and four center counts at evaluation argument one, without reserved
positions. The count of points with positive center uses the sum
of the two nonnegative coefficients, so also applies at any positive
argument. The identity below allows arbitrary reserved positions.

## Proof

Let N be the lesser of ten and cap(b)+1. For any integer-valued
function f of one coordinate let A be its sum at the indices below
N and B its sum over the remaining indices below ten. For a selected
output coordinate the signed sum is A, since the sign is one below
N and zero above. For an unselected coordinate it is B−A, since the
sign is negative below N and positive above. Prove this by splitting
the sum at N, taking the two cases of the output bit and commuting
constant integer multiples with finite sums. The result includes
N=10 and does not require a nonempty upper slice.

Apply this identity successively in w,z,y,x order. In the inner
sums all signs of the outer coordinates are constants and may be
moved through the sums. The resulting multiplier at every point
is the product of the four individual signs, hence calcOrient.
The charge is zero if the mass vanishes and otherwise mass times
calcTerm. For positive k it can also return zero whenever the
center vanishes, by the positive power in calcTerm. Finally the
conditional at zero orientation equals multiplication by zero.
This gives calcSum for every mask, without requiring nonnegativity.
For the alternative array formulation, partition the points by the
four comparisons with the cap. Combine each pair of entries along
one bit with the same A and B−A rule. After four steps the sign
of a surviving point is negative exactly for an odd number of
unselected coordinates below N, the same product as before.

Use a generic one-dimensional lemma and four linearity rewrites.
No concrete array or rank polynomial is evaluated by the proof.

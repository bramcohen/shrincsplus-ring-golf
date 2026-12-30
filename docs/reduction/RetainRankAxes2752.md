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

## Positive center counts

For a nonzero projected mass, each coordinate is either its actual
word digit or the sentinel N = cap(b)+1. All book words have the
same sum S by Paths.allowed. When all four coordinates are below
N, the projected tuple is an actual word. The first four summands
in center vanish, and its last summand uses the number of words
strictly smaller at all four coordinates. There are none because
their digit sum would be strictly less than S. This proves that
for positive k the inner all-low box can be skipped, including at
evaluation argument zero. In detail, use the fiber cardinality
projectionPrice to find a projected source whenever fastMass is
positive. Use cnt_eq and exactCount to identify the last count
with the cardinality of the admitted set. A positive cardinality
would give the impossible second word.

There is also no contribution if a zero coordinate precedes the
first sentinel. Every earlier center summand fails its sentinel
test, and every later count includes a zero threshold. Thus split
the remaining box by the first sentinel. Earlier coordinates run
from one through cap, later coordinates from zero through N. The
coordinate at the split is exactly N. Its output bit must be false
and contributes sign one. Earlier signs are one at selected bits
and minus one at unselected bits. On later coordinates use the
original axis rule with a singleton upper slice. The cases are
disjoint and exhaust the contributing points. With k zero the
same initial recursion uses the full lower range and keeps the
all-low box. Each case follows by splitting the axis at N, using
zero on the discarded ranges, and moving the remaining signs
outside the sum. This requires no additional checks on the books.

For k positive, counting before individual mass or sign tests gives
(1+N)^3 + (N−1)(1+N)^2 + (N−1)^2(1+N) + (N−1)^3 positions.
This is 1,400 at the first book and 2,952 at the middle book.
The positive masses there number 773 and 1,581, of which only
10 and 19 respectively have center zero at positive argument.

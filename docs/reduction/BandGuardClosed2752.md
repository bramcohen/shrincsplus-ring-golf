# A four-vertex count for the guard at 2,752

This is an optional way to evaluate the private-bit bound in
[BandSchedule §3](BandSchedule2752.md). It leaves the schedule unchanged.
Use [Sites §5](Uniform2754WorkerThreeEarlySites.md) for the column law
and [Guard](../../src/Alias29ContactsGuard.lean) for the bit tests.

## The only mixed pair

Translate the target to zero as in Sites. The two pairs of child sites
are {0,1} and {2,3}, in one order or the other. Name the two sites
of the target's chosen pair by S at its sibling and T at its leaf.
Name the opposite pair by the corresponding X bits. Read these four
names in site order as a,b,c,d. Each X bit also accepts R.

Each noncenter helper supplies at most a singleton or an edge of
the path a,b,c,d. Indeed, if R holds, the helper's mid is the
target's opposite or its other neighbor outside {0,1}. In the latter
case the helper has the same opposite as the target, and cannot also
have the same mid because doubling is invertible modulo 2049. Thus
in either case its children miss the target's chosen pair. Its mask
is exactly the opposite edge. Without R each bit supplied requires
the corresponding site among the helper's two consecutive children.
The endpoints 0 and 3 are not adjacent modulo 2049.

## Count

Fix the target column and the union of all center masks. Intersect
each noncenter mask with the missing bits. Discard empty intersections.
Give each remaining projected mask weight z times its multiplicity
among the 6120 offset-column choices. Write A,B,C,D for the singleton
weights in path order, replacing the weight by 1 at each already
covered vertex. Write L,M,N for the edge weights in path order,
zero for absent edges. The polynomial for the private-bit test is

    P(z) = (AB + L)(CD + N) + M(AD + AN + LD).

No projected mask can repeat since each selected helper needs a
private bit. Without the middle edge the two sides are independent
choices of an outer edge or the required singletons. With the middle
edge neither inner singleton is possible. Each endpoint of the path
still missing needs its singleton or its incident outer edge. Taking
both outer edges would deprive the middle edge of its private bit.
All the remaining choices work, including when a path endpoint is
already covered.

Each product counts the offset-column choices once per set. The
ordered count for h helpers is h! times the coefficient of z^h,
since all masks are distinct. Thus substitute z = g/(2048·1020),
average P over target and c center columns with denominator
1020^(1+c), and take the minimum with 1. The empty selection
contributes 1 exactly when the centers suffice. This evaluates the
relaxed private-bit test exactly and bounds the original selected
witness sum from above.

## Comparison and check

Every private-bit order strictly grows the union on each step.
Thus the ordered private-bit count is at most the strictly growing
count coefficient by coefficient, before averaging. The same
inequality holds after substituting any nonnegative rate, taking
the average and clipping at 1. One may keep an upper certificate
computed with strict growth when using the private-bit formula.

The [check](scripts/BandGuardClosed2752.py) uses the Sites column
generator and mask tests. It checks the path support and compares
the formula with direct enumeration of sets passing the private-bit
test on 488 distinct target columns times 16 missing masks, including
masks of zero center probability. Both polynomials have nonnegative
integer coefficients below 2^64. In degree h the direct choice
count is at most 6120^h by ordering each set canonically. The
formula expands into seven products, each bounded coefficientwise
in degree h by 6120^h, with h at most four. Since 7·6120^4 < 2^64,
equality at z = 2^64 checks every coefficient by uniqueness of
base-2^64 expansion. All 7,808 comparisons pass at `7152fc5b89`.

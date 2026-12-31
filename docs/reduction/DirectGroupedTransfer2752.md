# From the grouped integer to zeroNat

Fix 3≤q≤28, t=q−1 in Fin 28. Source names are at 275c88ebb.
Use the book, root, weight, ticket and moment identifications of
SourceReview2752 at that revision, including its correction for
positive residual at height zero. Use the integer N(q) of
[GroupedPair](Uniform2754WorkerThreeGroupedPair2752.md) §§2–4.
The comparison to prove for the direct rows of LowBillCensus is

    zeroNat t * 2^512 ≤ N(q) * directDen t.

Here is a transfer which does not require recording the much
larger exact value of zeroNat. By the *_eq theorems for the
following numerators, in order,

    zeroNat → sliceNat → wordNat → quickNat → fusedNat →
    reducedNat → packedNat → jointNat → pooledNat → directNat,

and SourceNatural.direct_eq, the left rational before rescaling
is sourceRow t. That row already uses commonPrefix, terminalNat
and the rounded raw fees. Domination of a different physical row
by N alone would not imply the displayed comparison.

## Prefix dominance

Use nonnegative masses indexed by the full marked state after
each step. Before merging widths, multiply by the width weight
including 10^6. The initial root charge uses its shift-500
integer, omitting zero lit count. Any paired lane with n<26
has an installed nonnegative shift-500 value. Rounding it to
32+8n bits increases it weakly. This agrees with rounding the
underlying positive part directly since the coarser denominator
divides the finer one. The true flag at j=k+n stays zero.
No inequality is applied before signed inversion.

At the first two steps use the expansion in GroupedPair §2.
After choosing ℓ lit positions and n₁ first activations, let
F=q−ℓ−n₁. Choosing e≤F further free positions replaces the
combined powers of u−1 and current by
u^(n₁+e)(u−1)^(F−e), with the same denominator u^q. All
multiplicities and age-two choices are unchanged. Pooling at
fixed state and e is exact because the second book is shared.
At each destination the common denominator for the weighted sum
is lcm of the weight denominators times 64^q times 2^(500+464).
Dividing up after removing 32 bits from this denominator gives
an upper mass at shift 32.

For steps 3 through 6 the free rates in **commonPrefix itself**
are 31/30, 481/480, 1 and 1. At rate r/d use the polynomial
(1+4X)^h (1+2X)^(c−h) (d+rX)^F on age-three count c with h
marks and F free positions. Multiplication by d^(q−F) puts the
whole row over d^q. Keeping the age-two binomial choices separate
gives exactly advance in RetainSat, with n<26 preserved. A
shift-32 input times the aligned shift-232 lane followed by
upward division by d^q 2^232 gives another shift-32 upper
mass. Induct on these four applications by entrywise monotonicity.
Expansion of the already grouped columns uses the two binomials
in GroupedPair §3. Every coefficient is nonnegative. No further
deletion of old bonuses is needed to dominate these columns.

## Equality of fee digits

Unfold raw in SourceMaskPrice and feeNum in
[RetainFeeGrid](../../src/Uniform2752RetainFeeGrid.lean).
Write K,j,d,b for the grouped indices, a=K−j, p=d−b, h=j+b,
L=q−K−d. Then p+s≤q for 0≤s≤a. Let D,H be the front degree
and front secondary index and E,U the rear ones. For overlap r
a nonzero term has r≤H≤D and s+r≤E, U≤E. The antidiagonal
constraint is

    (q+1)(D+E−s−r) + H−r+U = (q+1)p+y,     0≤y≤q.

There is no carry into the degree. Indeed the prospective degree
p'=D+E−s−r is at most p. The residual H−r+U is at most
p'+s≤p+s≤q. Thus p'=p and H−r+U=y. This also proves vanishing
for y>p+s. Put λ=D−r. Then 0≤λ≤p, r≤p−λ, E=p−λ+s,
D=λ+r≤p≤q−K, justifying the front truncation in prepare.
Conversely these ranges with 0≤H−r≤λ and 0≤U≤E reconstruct
one antidiagonal summand. The integer multipliers are
choose(H,r) and (p−λ) falling r. Region.short is D,E≤12,
early is D>12, late is D≤12<E. When E>12 both early and late
use high tables so their union is the full r interval. This is
exactly the boundary split in left_sums.

For a fine cell K<5 and h<6 take the actual front mask and the
rear key at h. At q≥13 and high, front pools equal cardinalities.
Rear pools for q≥13 and (high or s≥4). In that case isolated
4 and 8 use the second component popcount(band n)+[v=8] with
first component one. Allowed isolated indices 6..9 have different
first components and cannot enter this class. Nonisolated keys
pool by cardinality. Outside pooling use the actual row. These
are exactly xClass and zClass in RetainFeeTickets. For the coarse
choice, xMax uses all first masks. The indices of zMax on
nonempty isolated masks are the union of 0..min(q,5), the
allowed 10,11 and min(11,q,max(10,n)) for 6≤n≤q. These are
precisely the isolated rows produced by rear_rows, also for
6≤q≤9 when q itself is needed. The empty mask stays separate.

The exact fee summand has denominator 2^(42(D+E)+11s).
Include the assignment divisor 2^(11p), multiply by the grid
2^(64+5s+2p+8y) and substitute D+E=p+r+s. This leaves exponent
51p+42r+48s−64−8y in the denominator. Moving 42(p−r) bits
to the numerator gives the common shift 93p+48s−64−8y.
Multiply by p! and round up **after** summing. For feeUnitNum
only s=0 and D=p remain with shift 51p−64−8y. This proves
equality of the rounded digits, including any negative shifts.

## Remaining positive contraction

At step seven upper bound the native peak of the flag sum by
the peak after rounding each flag upward. Multiply by the upper
columns, align the activations and sum over n, then round up to
shift 32. The coarse case permits summation over first masks
before this rounding, since raw is independent of that mask.
In the fine case retain all fifteen choices. At step eight take
the maximum separately at each output C. For C≥6, priceTick is
zero except at index zero. In SourceThermal.contracted this
forces y and the three chosen powers to be zero, leaving
8^(q−C−p−s) · 2^74. The outside factor 8^C removes the
dependence on C. Thus one can sum those native peaks before
one upward rounding at 32+8b. This explains the collapsed
index c=min(C,6), without charging a separate rounding per C.

The product of (8+8X)^(h−c), (8+4X)^(a−s+l) and
(8+X)^(L−l), shifted by y and multiplied by the reversed
price polynomial, has coefficient q exactly contracted.
Indeed the selected powers u,v,w read priceTick at y+u+v+w,
which is at most q−c in index since y≤p+s. The factors
8^c, 4^(a−s) and a falling s are precisely those of cellNat.
After multiplying by the two lane factors the shift is
cellShift q a p + 32 + (32+8b) = fullShift q a p b.
Include choose(d,b) once outside. All products are nonnegative,
so these substitutions dominate sourceRow even when it uses
unrounded peaks. The packing bounds of GroupedPair §4 justify
reading the coefficient from the truncated integer products.
The result is N(q)/2^512. Multiply by the positive directDen t
and 2^512 to conclude.

Finally 10^6 N(q) ≤ pairTicks[t] · 2^512 implies
N(q) ≤ directLimit t by Euclidean division. This last step uses
the integral N, so it loses no tick even at equality.

This is a paper transfer using the cited identifications, including
the omitted-table comparisons in SourceReview. The source replay,
kernel validation and resource checks are separate steps.

# One rank product for a long common-denominator vector

## Approach and estimate

The last branch of emitVec applies each basis row and then scales
each output separately. The exact common denominator frequently
exceeds the two 590-bit limbs used by the preceding branch.
In the integer run at load 10 width 16 the maximum state mass
has 1466, 1739 and 2011 bits after steps four, five and six.
Use the product of WalkBill §5 for this branch. Only the central
coefficient of every rank dot is read, so there is no need to
pad between successive rows. At total n = 28 with 29 destinations
this uses 841 digits instead of 1653 for a stride of 57.
The synthetic integer check in scripts/RetainRankDot2752.py
compares 76 scalar sums, including unbounded input masses beyond
the two-limb case.

## Proof

Write c = k+n. Fix the outgoing flag and tag. For 0 ≤ e ≤ n,
let A(e) be the exact packed word returned by cachedBill with
the basis vector at e. The unscaled coefficient of destination s
is T(s,e), the s-th 1363-bit digit of A(e). Retain the original
word and its existing digit extraction. In particular this identity
does not ask that an arbitrary sum of incoming masses fit in a
1363-bit lane. A zero word has every digit zero.

Put w = n+1. Flatten T using the index sw+e. Correlate V with
this flattened vector by Products.corr n (cw), then read offsets
sw for 0 ≤ s ≤ c. The existing corr_eq applies because sw ≤ cw.
At sw+e the quotient by w is s and the remainder is e. Thus
the read at sw equals the sum over e of V(e)T(s,e). Equivalently
multiply the reversed input and the flattened matrix, and read
digit sw+n. No pair from the neighboring rows can contribute
because e lies between zero and w−1. The radix in Products.corr
uses the two coefficient sums and is valid without a mass bound.

Emit a single destination with this coefficient, omitting zeros
and using the original tag reset at s = c. Against any price F,
expand the value as a sum over s of the product with F. Exchange
the finite e and s sums and pull V(e) out of the inner sum. This
gives exactly the value of the concatenated, scaled original
basis outputs at this flag and tag. Add all eight such identities
and apply the original common stage multiplier. Distributivity
identifies the result with the fallback in emitVec. The smaller
branches and the invalid-row branch keep their original values.

The bundle uses the same key and order. Replacing a row renderer by
one with equal value for every continuation leaves the value on the
whole bundle unchanged by induction on its list. Append the same
regular remainder. Since radix sorting and combination preserve
value, induction over the six stages with the ordinary transition
as the preceding continuation gives the same final value. Fresh
columns at each stage are unchanged. This proves the substitution
for the terminal continuation too.

## Cost before Lean

Prove the correlation and the exchange for variables, separating
the generic sum argument from the eight flag and tag cases. Check
no actual rank words in this proof. The output list length before
sorting is at most 8(c+1) instead of 8(n+1)(c+1) in the fallback.
A product has at most (n+1)(c+1)+n digits including its trailing
part. For input masses below 2^6501 and at most 29 terms the
stride is at most 6506+1373+1 bits, hence at most 855965 bytes
for the product at 869 digits. No such mass limit is an assumption
of the identity. These are per-product sizes, not an aggregate
memory or runtime guarantee.

## Direct basis entries

The rectangular path uses cachedBill on one basis vector for each
early count e. The inner sum of pay terms is zero if e is outside
the summation range. Otherwise the unique surviving term has
coefficient one. To see this, induct on the length of the sum.
If the last index equals e, the shorter sum vanishes and the
last term contributes the required word. Otherwise the last
term is zero and the membership test agrees with the shorter
one. Apply this to the narrow lane or the broad matrix word,
with the existing stretch multiplier in the broad case.
At degree 28 this replaces 29 basis tests per lookup with one.
It changes no packed digits and requires no reduction of actual
matrix entries in Lean.

## Short signed sums in the ordinary step

Use the signed projection from RetainRankAxes2752 at the first and
middle blocks as well. The positive-center grids are at most 1,400
and 2,952 points respectively. Only the narrow branch (e+l ≤ 5)
requires this substitution. Each matrix has eight Boolean triples
per output tag. For tags zero and one, seven of the triples vanish
before evaluating the guard, since they have a nonempty paid word
and only tags two and three can then be returned. Keeping only
the false triple in each of these two cases reduces 32 quote
positions across four tags to 18. No numerical test is needed.

For a block b with Law b, replace the signed sum inside the guard
by shortRank. Equality of the entire code follows by exactRank
through the same natural conversion and leaves the guard unchanged.
Apply this at all blocks using allBooks. When the tag is below two
the omitted seven quotes each have some one of a,c,r true, so
each term is zero by the two tag tests irrespective of the outer
paid condition. Otherwise use all eight quotes. Substitution gives
equality of the resulting matrix and hence of its widening at the
canonical width and block. The cache wrappers apply the same
functions to the same arguments and preserve this equality.

Replace the lookup in the ordinary vector sum and its basis case.
This leaves both the single and split row emitters unchanged by
function equality. For more limbs, substitute the same bill
equality on each limb. When the limb guard fails, substitute the
row and basis equalities in the three fallback branches. Thus
the entire vector is equal as a list, so the existing bundle and
mass proofs can use it by rewriting. Only the book support proof
needs the full mathematical imports, and it is supplied when the
forward pass is assembled.

### A first-block check at the matrix radix

Use width 16, k = 1, e = l = 0, both incoming flags false, output
flag true and tag zero. Only the empty paid word remains. Its
output mask selects the fourth coordinate. The weight of each
surviving center is therefore eight times the sixteen from the
four unreserved factors, times the signed projection mass.
Writing each center as A + B R, sum 128 times each coefficient
with sign (−1)^(population−1) over projections containing that
coordinate. The first book gives 4,744,960 and 773,248. This tests
one short matrix entry at R = 2^512 with at most 1,400 positions,
562 having both nonzero mass and nonzero center after sign tests.
It does not require widening, computing the other tags or listing
any of the rank polynomials as numerical input.

The following local probe passed in 8.21 seconds at 959,332,352
resident bytes.

```lean
import RetainRankDispatch2752
open RetainPacked2752
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536
theorem firstAxis :
    RankDispatch.matrixAt 16 1 1 0 0 false false true 0 = 4744960 + 773248 * 2^512 := by
  decide +kernel
#print axioms firstAxis
```

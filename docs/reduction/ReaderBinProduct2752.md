# One product for a clipped erasure row

W21.109 targets only the column regeneration charge in W17.BP2.
Use Uniform2752InteriorBandSieveBinsPack at 3ebc95883 and its opens.
All formulas use Nat. The incoming aggD tables and their checks stay
unchanged. Share expanded words by (e,c) and reversed factors by i.

~~~lean
def wideAgg (e c : Nat) : Nat :=
  encB 288 12 (aggD (c % 7) (c / 7) e)

def gapFactor (i m e c : Nat) : Nat :=
  sliceN 288 (wideAgg e c) (129*m+i) (129-i) * 2^(288*i)

def revFactor (i : Nat) : Nat :=
  packR 288 (fun j => (erasV i).getD (128-j) 0) 129

def clipProduct (p : Nat) : Nat :=
  (p / 2^(288*129)) * 2^288 + p % 2^(288*129) % (2^288-1)

theorem rowSum_product (i M e c : Nat)
    (hi : i < 34) (hM : M < 34) (he : e < 3) (hc : c < 21) :
    rowSum i M e c =
      clipProduct (gapFactor i (M-i) e c * revFactor i)
~~~

## Proof

Put B = 2^288, m = M-i, A g = aval e c m g for g ≥ i
and zero otherwise, and E d = (erasV i).getD d 0. All indices
g,d here range from zero through 128. By aggD_ok and aggD_small,
encB_eq and encW_eq at width 288 give the same coefficients as at
width 72. Indeed both fields at index 129*m+g reduce to look by
field, with index below 4386 and value below 2^50. Use field_slice
and packR_fields on the 129-i digit slice. Multiplying by B^i
puts the fields at their initial indices and zeros positions below i.
Thus gapFactor is the sum of A g times B^g. Reindex j by d = 128-j
to express revFactor as the sum of E d times B^(128-d).

Their product is the double sum of A g E d times B^(128+g-d).
The total unweighted mass T is bounded by
129 · 2^50 · 2^224 < B-1 using erasV_length, sum_getD and
erasV_small. Split the product at g ≤ d. That part U has exponents
at most 128 and is at most T B^128 < B^129. Each remaining
term has a factor B^129. Consequently the first summand of
clipProduct gives exactly the part with g > d, now with exponents
g-d. The remainder of U modulo B-1 is the sum of its unweighted
coefficients, since B is congruent to one and the sum is below
B-1. This proves clipProduct equals the double sum weighted by
B^(g-d) with saturating Nat subtraction. The strict bound matters
even for a carry-free product. A lone mass B-1 at exponent 128
would otherwise collapse to zero.

At fixed g the d ≥ g terms give wt (erasV i) g 0. The map
d ↦ g-d on d < g bijects onto 1 through g, with inverse
l ↦ g-l. These are exactly the remaining nonzero candidate
coefficients of wt, since g < 129. Expanding packR in wtN via
W2_eq now gives rowSum_product by distributivity. This includes
i = 0 and g = 0. Keep rowN's original key predicate and final
modulus, which clips positive fields above the maximum gap.
Use the theorem before closed checks, so no conversion check
evaluates the old sum. Short circuit a zero gapFactor.

## Evidence and trade

Run python3 -I -B docs/reduction/scripts/ReaderBinProduct2752.py.
It reconstructs all 34 erasure vectors by capped shifts from the
unit mass and reads the seven historical AggData sources. It
uses direct wide coefficient placement per size, independently
of the proposed encB implementation. The full 72828 words have
13022 live inputs with 1535990 candidate g terms. All 156588
positive entries agree with BinsData and there are no extras.

Price one product, slicing and clipping at 200 μs per live word
against 400 μs assumed in BP2, at 30 traversals and one combined
pass per traversal. Gross saving 78.132 CPU s. Reserve 18.132 s
for the wider shared aggregate and proofs, net −60 s split −42
elaboration and −18 replay at 30% replay. Add 22000 B and zero
μG. No credit for empty words or projection savings in W21.108.
With unshared wide expansions this option could lose time. Pilot
BinsData4 and a main consumer before adoption. No Lean result
or measured CPU saving is claimed.

## W21.109 independent arithmetic audit

The second pass of the same script compares the unmasked rowSum
with clipProduct before the key predicate and maximum-gap cutoff.
It builds the two encB words at widths 72 and 288, uses the
proposed slice verbatim on the latter and evaluates the wt sum
from the former using the same recurrence vectors. It checks all
37485 distinct (e,c,M-i,i) combinations with saturating subtraction,
of which 13380 have nonzero unmasked sums. All match. Over the
fixed-length little-endian output words in script order the SHA256 is
fbd4232d4f257f8fe4da00e749d0beb4823fc6564721c4b33aacc10bf5945393.
This updates evidence for W21.109 only and leaves its prices unchanged.

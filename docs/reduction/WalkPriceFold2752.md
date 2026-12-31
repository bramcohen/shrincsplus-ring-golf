# Fold Walk prices before the hot sum

Use the integer formulation in
[Menu](scripts/Uniform2754WorkerThreeMenu.py) and the comparison
with [WalkBill](scripts/Uniform2754WorkerThreeWalkBill2752.cpp).
For a fixed q,c,s let p,D be the two selected counts and put

    A=c−s,   L=q−c−p−D,   on=s+p.

The panel requires all l=0..L in the fee input of
[WalkHotProducts](WalkHotProducts2752.md). This calculation
generates them with two univariate convolutions once the
residual price column is formed. It also uses the direct
overlap recurrence.

## Normalization

Divide the unshifted terminal value at j,i by 256^i. For j≥6
the price is the unit at i=0 only. At each j<6 take an upper
bound for the normalized price and clip at J as in
[DirectCapPrice](DirectCapPrice2752.md), using the maximum
at all indices J..q−j for the final entry. At index i the
unscaled price is now bounded by 256^i times that clipped
entry at min(i,J). For j≥6 and J>0 the unit is unchanged.
Use Z for the folded shift. Every initial ticket index y
acquires 256^y, and the cold and hot slot factors become

    C=1+Z/8,    H=1+Z.

Indeed the two original shift rates are 1/2048 and 8/2048.
All order comparisons are made on nonnegative expressions.
The pricing operation at an index beyond J uses the **same**
tail value, never zero because of a truncated product.

For a front term x(λ+r,i+r), rear z(w+a,a,u), write
D=λ+w with r the overlap and a≤A. The n,e of Menu.sparse
are λ+r,w+a. At y=i+u the normalized ticket product has
factor

    D! (w↓r) choose(i+r,r) (A↓a)
         · 2^(8y−53D−42r−53a).

Here both ticket integers have denominators 2^42 per degree.
The remaining assignment denominator is 2048^(D+a).
This is also obtained from Menu.dot_product by using
length=q−j−D−a and canceling its powers of 2048 against
divisor. Hence take the A and B polynomial formulas of
[DirectFactorFees](DirectFactorFees2752.md) on the **Walk**
tickets and multiply them respectively by 2^(−2λ) and
2^(−2w−5a). Multiply by choose(D,λ) and A↓a as above.
There is no direct 2^64 grid factor here. The three order
ranges are unchanged and the packed recurrence of
[DirectOverlapShift](DirectOverlapShift2752.md) applies.
Use exact rational values or separate upper inputs. The
direct two-tick error estimate does not price Walk errors.

Apply H^(A−a) and H^(on−j) to the product for survivor j
and weight by the final rank, summing over masks, λ,a,j
and the order ranges. For j≥6 use the unit column so the
second power does not change its read at nonnegative indices.
The early count in Menu.dot_product is A−a+on−j+l because
recent=c+p+l. For j<6 all copies are accounted for, since

    A−a + on−j + L = q−j−D−a.

For a fixed p,D and late lane, let V_k be this common
response with k further shifts, before the L residual slots.
Use the folded adjoint of DirectCapPrice for the positive
sums. Include the original scaling factor in V or keep it
outside. The remaining expression is C^(L−l) H^l against V.
Take the original ceiling separately for each l **after**
this expression.

## Two positive binomial transforms

Let B(f)_j=∑_{i≤j} choose(j,i) f_i. Form

    f_i = 8^i V_{L−i},    y=B(f),
    g_t = 7^t y_{L−t},    z=B(g).

Then z_l divided by 8^L is the required response. Multiply
the residual polynomials by 8 per factor and write
8+8Z=(8+Z)+7Z. Choosing t factors of 7Z leaves
(8+Z)^(L−t) shifted by t. Choosing i constants of 8 in this
last power reads V_{L−i}, proving the identity including the
case L=0. No sign cancellation is needed. For integer f, put
b_i=L!/i!. The ordinary product of the two coefficient rows
(b_i f_i) and (b_i), at digit j, times j! divided by (L!)²
is B(f)_j. The division is exact. For dyadic or rational data
clear a common denominator first. A radix above the product
of the two sums at one suffices for packing.

## Checks

    python3 -I -B docs/reduction/scripts/WalkPriceFold2752.py

The test uses cached terminal inputs in the 74-bit direct
normalization as example columns, cutoffs 7 through 10,
all offsets and all remaining lengths in range. It compares
125860 results with explicit binomial expansions of C and H.
SHA-256 of the indexed result lines is
`d748fb35ea722ba232aeeaa56633aa91ac0486440d666217c2a3d33049d5c56c`.

For the price cost use the original Walk bound mantissas
instead of the example columns. Use the tree in
[WalkFrontPools](WalkFrontPools2752.md) with no panel pooling.

    python3 -I -B docs/reduction/scripts/WalkFrontPools2752.py "$tree/docs/reduction/scripts" 22 9 8 7 10

The driver maximizes the input after subtracting 8i from
each binary exponent, then restores 8i at the output index.
It uses the original full-degree contraction to check the
numerical effect of the substitution at rank 6/5 and hot cap 1.
These entries do not include the separate panel approximation.

| J | width sum in billionths of one μG | excess over installed | increase from clipping |
|---:|---:|---:|---:|
| 9 | 10728486254 | 76537986 | 1166184 |
| 8 | 10735671447 | 83723179 | 8351377 |
| 7 | 10772173044 | 120224776 | 44852974 |
| 10 | 10727377217 | 75428949 | 57147 |

SHA-256 of the four numerical reporting lines beginning with
the load, with LF, is
`5fc9f0df33268a937ff612449ab012f9023cacf42fe6624013426c97cece31b1`.
This used the same cached load input as the earlier rank
experiments. No complete resource or joint price claim follows.

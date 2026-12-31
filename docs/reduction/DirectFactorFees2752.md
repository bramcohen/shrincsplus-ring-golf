# Separate the direct ticket factors before contraction

Use the notation of [GroupedPair §§3–4](Uniform2754WorkerThreeGroupedPair2752.md).
This is an upper test for the rounded fees themselves. The masks
and high-region switch are retained. At load 22 it adds at most
0.000000014911 μG to the c≥7 open-prefix comparison.

## Two tables

Write d here for λ, w=p−d, and i for the free front exponent.
Use three disjoint regions of (r,s).

| region | front orders, 0≤r≤w | rear marks, 0≤s≤a | tickets |
|---|---|---|---|
| short | d+r≤12 | w+s≤12 | low |
| early | d+r>12 | w+s≤12 | high |
| late | all | w+s>12 | high |

For each region retain the indicated r on the front and s on
the rear. Empty regions contribute zero. Define dyadic polynomials

    A(M,d,w)ᵢ = d! ∑ᵣ (w↓r) choose(i+r,r) x_M(d+r,i+r)
                        · 2^(8i−51d−42r)
    B(v,w,s)ᵤ = w! z_v(w+s,s,u) · 2^(8u−51w−48s).

Here i≤d and u≤w+s. Use the original pooling and keys at K,h.
For a fixed s and mask pair the unrounded integer-grid fee is

    P = 2^64 ∑_{d+w=p} choose(p,d) ∑_{regions admitting s} A B.

Indeed choose(p,d)d!w!=p!, and the exponent is
64+8(i+u)−51p−42r−48s. This matches the shift in
[DirectGroupedTransfer](DirectGroupedTransfer2752.md). In
particular P includes the p! multiplier. The empty rear has
w=s=0 and B=1. It uses the corresponding A with r=0.

## Approximation and bound

Choose M₀≥0 so every coefficient of A and B is less than
2^M₀. The driver uses the maximum of zero and the numerator
bit length less the signed denominator exponent over nonzero
inputs. Take b₀=100+M₀. Replace A,B by their coefficientwise
upward approximations on grid 2^(−b₀). Call the resulting fee
polynomial P'. For each product of two coefficients the excess
is at most 2^(M₀+2−b₀) = 2^(−98). For fixed y there are at most
29 contributing pairs i+u=y per region and at most two regions
at fixed s,d,w. The sum over d of choose(p,d) is at most 2^28.
Thus for each coefficient

    0 ≤ P'−P ≤ 2^(64+28−98) · 58 < 1.

For 0≤y≤p+s use P' plus one at y, with zero elsewhere. This
dominates ceil(P) and exceeds it by less than two. The bias
must be added once after the sum, including the region split.
The bound remains valid for an empty rear if positive s are
charged only in the error estimate. In a packed version use
integer coefficients on denominator 2^(2b₀−64) for this fee.
One may keep the bias as an independent term. Where the original
fee bound 2^94 holds, the new one is below 2^95. The product
bound of GroupedPair §4 therefore permits stride
512+2b₀−64 for the final scaled contractions. Individual partial
results also need a carry bound when a subsequent factor can
vanish. For example the rounded A and B integers have at most
M₀+b₀+1 bits each. Multiplication by their complementary scale
and mask sums must be checked for the chosen evaluation order.

## Distribution

In the fine region, at fixed d,w and region the mask-dependent
contraction of the product part factors as

    (∑_M U*_M A'_M)
      (∑_{s admitted} a↓s 4^(a−s) (8+4X)^(a−s)
          ∑_v D*_v B'_{v,s}).

Multiply by choose(p,d) and the grid factor outside. This follows
by distributivity since the first parenthesis is independent of
s,v. The D sum includes v=0 on its original support. On the
coarse side use the same algebra separately on the two choices
of rear. The rearrangement removes the joint mask index from
the fee tables. Its value as a time optimization depends on reuse
of the two parentheses, including sharing the rear over p at fixed
w,a,j,b and K. Here b is the original number of new entrants at
the last step. No timing claim follows from distributivity alone.

## Price of two ticks

Compute J exactly like N with every fee replaced by the
polynomial of ones through p+s for each s. Use the aggregate
left lane, all sixteen last masks summed and multiply the
extracted digit by 15 in fine cells, by one otherwise. This
bounds the actual unit response. In fact every fine left lane
is bounded by the aggregate even after upward rounding, and the
extra terms for the empty rear are nonnegative. All digit
bounds used in this calculation are the original bounds because
the 15 is applied outside and the artificial fee is below 2^94.
By positivity the new upper result is at most (N+2J)/2^512.

Reproduce with

    python3 -I -B docs/reduction/scripts/DirectFactorFees2752.py

The replay used cached books and grouped columns for load 22
with the [zero late](DirectZeroLate2752.md) prefix cutoff C=7.
It gives front and rear orders 9 and 21, b₀=121 and
ceil(10^12 · 2J/2^512)=14911. SHA-256 of the single output line
with LF is
`f1a00a9087b5098bcd996a0b38933c6569bd43a830fac1e68ffe9327193b06a4`.
This test checks the input bounds and the surcharge. The proof
above supplies the product comparison. Other loads and aggregate
kernel costs are open.

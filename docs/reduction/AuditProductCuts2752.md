# Product panel checks

ProductCuts at 1430b5574, final section, passes for 11.2.2–4
and their children as a sufficient test. I checked the indices
against CellCommon.pairLane, checkStepFast and checkWellFormedAt.
The specialized Cell6_16Defs well-formedness uses the same indices.

## 11.2.2, .1 and .2

Put R = 2^144 and M(n,b) = (2^b−1) ∑_{i<n} R^i with b ≤ 144.
Division by R shifts one digit. For n+1 the mask has remainder
2^b−1 and quotient M(n,b). Thus the digit assertion for bitwise
AND follows by shifting i digits and retaining the low 144 bits.
The mask is zero above the indicated digits.

For the guard let t = y−x in naturals. Retain x ≤ y, so y = x+t.
If x and t equal their respective 143-bit masks, each low digit
is at most R/2−1. Their sum is at most R−2. Consequently the
remainder of the sum is the digit sum, and the quotient is the
sum of the quotients. Apply induction with the shorter masks,
with no digit obligation at n = 0. Therefore each y digit
dominates the corresponding x digit. The order test matters.
Without it x = 1, y = 0 gives masked difference zero and passes
both mask tests. Conversely x = y = R/2 passes digitwise and
fails this guard. Do not use an equivalence.

In the fast step shift the target by 576 bits to remove four
digits. Each of the next 48 digits reduced modulo 2^76, then
multiplied by 2^68, is ≤ R−2^68. Hence the shifted product
has digit i equal to 2^68 times that reduced digit. Removing
the reduction only increases the right side. The unreduced
target digit i+4 is pairLane tp (i+1), even at i = 47.
Apply the guard with x = ap.2. Preserve the separate ap.1
bound, top comparison, term checks and support test. For
the rounded-up builder the difference per digit is below 2^68
when there is no clipping or rounding carry. The earlier Python
replay found 142 as maximum top bit length on its visited states.
That observation alone cannot verify all supported bank rows.

## 11.2.3, .1 and 11.2.4, .1

Write aᵢ for digit i of tp.2. The 72-digit guard on
(tp.2 shifted right 144, tp.2) yields aᵢ₊₁ ≤ aᵢ for
0 ≤ i < 72. Its extra comparison through digit 72 is harmless
for sufficiency. From a₀ = a₃ = tp.1 obtain the four low
copies. From a₅₁ = a₇₁ obtain the high copies through 71.
For 4 ≤ i ≤ 51 substitute r = i−3 into pairLane, using
1 ≤ r ≤ 48. For i ≥ 52 the clamped index is 48 and uses
a₅₁. This proves all 72 padding equalities. At lane zero
monotonicity is a₄ ≤ a₃ = tp.1. At lanes 1 through 47
use aᵢ₊₄ ≤ aᵢ₊₃. Retain tp.1 < R. No extra padding at
index 72 is needed by the old specification.

As a check on the guard proof, exhaustive enumeration over all
0 ≤ x ≤ y < R^n at (digit bits,n) = (2,4),(3,3),(4,2)
gave 256, 4096, 4096 passing pairs respectively and no violated
digit comparison. These counts are also (R/2)^(2n) by choosing
the masked x and difference freely. No integrated timing or
kernel claim follows.

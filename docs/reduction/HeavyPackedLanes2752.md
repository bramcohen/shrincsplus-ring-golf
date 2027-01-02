# Two terminal evaluations per H3 inventory

For [FinalDate](FinalDate2752.md), raising the prefix cutoff alone
does not remove the computational bottleneck. With the reviewed
integer replay, raising the cutoff by 8 bits exceeded the installed
cap by 220 ticks at (32,29,43), 22 at (32,39,37) and 8163 at
(64,45,43). At (16,29,36) raising it by 16 bits exceeded by 4.
These are engineering probes, not inputs to the proof.

## Linearity

For fixed lanes let T(F,c,r) be applyLanes on terminal F. By induction
on the list of lanes,

    T(carried F a b,c,r) = a T(F,c,r) + b T(F,c+1,r).

In each of the three branches the c-shift commutes with the update.
Distribute the sum over templates. At stop 40 use F=Coins.Forty.due
and the two sums of offFee and carryPrice. At stop 44 use F=countPay
and sum sizeFactor and sizeFactor times endRate. Both lane values
are independent of degree, h and z. The tail at 40 uses neither.

## Computing both evaluations by natural multiplication

Suppose F has nonnegative integer numerators bounded by U with
positive denominator D on c+r≤n+1. Set w=n+2 and M=w²−1.
For any base B>U·4096^n encode the numerator at (c,r) as the
base-B digit at M−(w c+r), with zeros in other square positions.
Multiply by one factor per lane,

    stay + extra B + join B^w,

where the three integers are 2048 times the corresponding rates.
Each sum of integer rates is at most 4096, including the stop-44
center when the denominator of the join rate is one.

After t factors, at each index for c+r+t≤n+1, the digit equals
D·2048^t times the corresponding T. To exclude carries into these
digits one must bound *all* lower digits, including those outside
the triangle. Maintain a global digit bound U·4096^t. A shift by
k places contributes zero below k, otherwise the digit k places
lower. At every place the sum of the three digit products is
bounded by the next global bound, strictly below B. Induct on
the place using quotient and remainder to establish the digit
formula without assuming carry absence. Inside the triangle all
three predecessor places exist. They are the indices for (c,r),
(c,r+1) and (c+1,r). Induction on the lane list now proves the
claim. Read at M and M−w. For the three runs of repeated lanes
use ordinary powers of their factors. No polynomial expansion,
floating point or bitwise test on a signed rational is needed.

This replaces the exponential lane sum. It does not certify the
prefix or produce the terminal table itself.

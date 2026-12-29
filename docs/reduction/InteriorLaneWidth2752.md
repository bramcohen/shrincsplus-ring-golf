# J3 — reducing the lane width for the exact load formula

Use the notation of [InteriorLoadBound §§2–5](https://github.com/bramcohen/shrincsplus-ring-golf/blob/004118134804e1ee454d4458ba4dda8bbb4e2301/docs/reduction/InteriorLoadBound2752.md).
The threshold split lets one tighten the digit bound before
evaluating any packed rate. The following change affects only
the arithmetic inside each lane.

Let u be the inclusive upper rate after intersection with all
earlier tests and the rate range. Discard empty intervals. Put
t=m+k and x₀=Fₜ(u). For x₀=0 or A=0 return zero.
For a common divisor e>0 of A and Z take

    s = bitLength((Z/e) x₀)
    v = bitLength(ceil(A x₀ / Z))
    C = floor(2^s A / Z).

With lane width W check s+v≤W and v≤224. Use base D=2^W
throughout, including masks and the high bit at W−1.
In §4 replace the 400-bit output mask with (2^v−1)E.

For x=Fₜ(r) in the active interval the approximation loses less
than x₀/2^s < 1/(Z/e) when x>0. The reduced fraction's denominator
divides Z/e. Hence the ceiling is unchanged, including equality
at an integer. Also Cx ≤ 2^s(2^v−1), so adding 2^s−1 stays below
2^(v+s). Every digit operation is therefore exact. To skip a
second division one can choose v by any sufficient upper bound
and check A x₀ ≤ (2^v−1) Z. A failed size check calls for a wider
lane or the scalar formula.

The sum of all 40,945 short weights has bit length 35. Together
with the long weights of bit length 220 in aggregate this gives
a bound below 2^445 after weighting terms below 2^224, even
combining all columns and all i for one h. The payment divisions
cannot increase a natural numerator. This leaves the high bit
free already at W=448.

## Two choices checked on the tuned grid

For W=512 use the explicit divisor

    e = (8g)^l · 2^min(224+9l+2(k−l), 11t).

Take the zeroth power as one. When l>0 a nonzero A forces
g>0. Then d=104g=13·8g, so the divisor is available in Z.
In A each of the first l factors 12g paired with 1024 yields
(8g)·3·2^9. The other k−l factors 12g supply at least two
powers of two each, and S supplies 224. Hence e divides both.
The largest observed s+v was 488 and the largest v was 207.
This version needs no gcd calculation. The maximum word for
14 rates is 7,168 bits. For W=448 use e=gcd(A,Z). The largest
observed s+v was 440. The maximum word is then 6,272 bits.

Both versions matched all 4,368 individual grid outputs against
the original sieve using integer arithmetic. These bounds are
for the sampled rates. Recheck the guard on any additional
nonempty intervals when using all rates. In particular using
only the common power 2^min(224,11t) can already fail the
512-bit check at q=20, m=2, g=48, k=17, l=13, i=0, where
s=346 and v=167. Keep the width checks inside the certificate.
The comparison is about operand sizes. Kernel time for
the additional scalar calculations remains to be measured.

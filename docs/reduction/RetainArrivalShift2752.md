# Evaluating arrival factors by shifting at 2752

## Approach and estimate

The packed arrival polynomial has large gaps between its three
nonzero terms. At q=18 the ordinary stride is 288 bits and a late
step advances 5472 bits. Replacing a multiplication by this polynomial
with additions of shifted small multiples avoids a product of two
long words. The effect should be measured separately for fresh and
ordinary arrivals.

## Proof and cost

Let E=2^bits and H=E^(q+1). For any word W and nonnegative rates
a,b the identity

    W (1 + a E + b H) = W + ((a W) << bits) + ((b W) << (bits (q+1)))

is distributivity. Iteration gives all powers including exponent
zero. For ordinary arrivals apply the original neutral factor first
and then the same factors for ages two and three with the two
original tag counts. Each call uses exactly n steps, with n ≤ q.

For a fresh source let A=1+u(E+H), B=1+u(2E+H), and N be the neutral
factor, where u is twice the step denominator divided by 4096.
Let W be the current prefix and P=A^(c−1) at the start of step c.
The update is W N + x P A + y P B. Compute P A and P B by shifts,
reuse P A as the next P, and multiply the two words by the scalar
prefix masses. This yields the original update by distributivity.
The final marked factors use zero early coefficient. The recurrence
takes one pass over the old counts instead of independent powers.
All strides, mass factors and the order of tag trimming are unchanged,
so the original coefficient bounds apply.

## Checks

Run scripts/RetainArrivalShift2752.py to compare with the earlier
formulas. At loads 6, 18 and 28, all 612 ordinary test words agreed.
At load six all 4158 fresh words agreed with a synthetic mass at
each marked source and all 18 width-stage pairs. In an additional
load-19 comparison of 405 ordinary words with mixed tags, the shifts
took 0.036 seconds and the original products took 0.313 seconds.

With both shifted readers enabled, the load-ten run matched all
three full numerators. The run took 68.10 seconds elapsed and
55.13 seconds of user time with 356,827,136 bytes peak resident
memory. Elapsed time includes contention on the shared machine.

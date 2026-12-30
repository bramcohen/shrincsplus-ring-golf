# Sharing the lower capacity checks

In SignLogHeapSchedule2752 each interval of the capacity step function
is checked once for cap_sum and again at doubled indices for square_sum.
Use one certificate per interval [2a,2b), stating that its capacity
is constant v. For a ≤ i < b, 2a ≤ 2i < 2b, and twin_cap makes the
capacity at 2i+1 equal to that at 2i. Hence pair is constant v*v on
[a,b). The existing flat lemma now gives both sums from one certificate.
All endpoints are even, including the HT1 transition at 496.

Compose the interval equations by transitivity from split and congruence
of addition. This keeps the concrete finite sums out of repeated rewrites.
Only arithmetic of natural number endpoints and constant values remains
to reduce. The public statements and their applications are unchanged.
The estimated change is 58 schedule simplifications down to 29, plus
one generic doubling argument. No elapsed time or memory claim is made.

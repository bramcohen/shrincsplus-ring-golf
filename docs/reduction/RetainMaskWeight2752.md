# Terminal mask weights for 2,752

Use a four-bit integer m for the mask. At position d the mask must
contain d. The due word retains the bits below d, shifts them left by
one place, and fills bit zero with the incoming bit. Its population
count r controls the first-position exclusion and the payment scale.

There are only 128 combinations of d, incoming bit and m, of which
64 contain d. For each combination the two mask conversions can be
checked at each of four bit positions. At fixed counts (k,E,L) compute
the row only for s+(q-k-E-L)+r at most q and
2r at most E+L strictly below 26+2r.

For E+L at most five, use the direct rank code with the due word
and m. Above five use the unrestricted code with the due word alone.
In both cases compute the base as one plus the code at 1, evaluate
the code at that base and extract digit s by division and remainder.
The direct rank identity and freeAt identity identify these digits
with unitCoeff and fullCoeff. Add the two Boolean lanes and multiply
by four exactly when r is zero. This recovers the original weight
without an upper approximation.

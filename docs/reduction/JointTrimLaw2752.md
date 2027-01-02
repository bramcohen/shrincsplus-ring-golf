# Exact test law for the visible rank table (6.2.2.13)

For a block b let n be its radix and D = n*16. Given target
digit t, initialize at (15,0,1), combine with forced M copies
of the digit law at M.force, then c copies at 0 and finally m
copies of the enabled-date sum of digit laws. Call the resulting
functional P t. Keep the bracketing of block and copies.

The raw block list at t represents P t with denominator
D^(forced M+c+m), by the three crossed laws and exponent
addition. The target is sampled once outside these three
operations. Multiplying its average by n and distributing the
common denominator over that sum therefore gives the sum over
the exact flatMap in rankTable. In particular the denominator
is n*D^(forced M+c+m), including when all counts are zero.
The mask computation never samples a new target for a helper.

Restrict the observation F to zero whenever the survivor count
exceeds M.after. Induction over the raw list identifies the sum
of this restricted observation with the sum of F over trim.
Thus the visible list in rankTable represents this restricted
average with the same denominator. No mass beyond the cut is
redistributed, and no positivity of F is necessary.

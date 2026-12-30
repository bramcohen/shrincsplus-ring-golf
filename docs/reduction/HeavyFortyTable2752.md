# Exact stop-40 terminal numerators

Use Census.end4Eq from Uniform2754ChainOrderedProofNativeTerminal.
For a valid FastEnd.Book L and all i,r it gives the exact identity

    due(i,r) = second(L,0,i,r) / (32400^(i+r) · 2025 · 1020^5).

The numerator is signed. To take its natural part first obtain
nonnegativity of due from Batch40.dueNN using i centers in an
(i+r)-element population, then multiply by the positive denominator.
Thus toNat preserves the numerator. A valid book exists without
any precomputed table. Take a single line at k=j=d=0 with z
the value of compressed4 at 1 plus one and v its value at z.
The existing same4 identity proves both line tests; all other keys
use Book.read's normal fallback.

For n lanes set D=32400^(n+1) · 2025 · 1020^5. Within i+r≤n+1
multiply the natural numerator by 32400^(n+1−i−r); elsewhere put
zero. The resulting integer is exactly D·due there. A bound U is
the sum of all entries of the square of width n+2. Use base
1+U·4096^n, which works even if U vanishes. At 36≤j<40 use
J=2048/2^(39−j) with the three (stay,extra,join) integer factors

    (2048−J,0,J), (2048,16,4), (2048,1,1).

The largest sum is 2068. Apply [HeavyPackedLanes](HeavyPackedLanes2752.md)
at the two required digits. This computes the exact fee even on
large rows. The upper relaxation beyond eight from FinalDate is
unnecessary for this identity. Exact fallback evaluation is a
reference specification. Its running time is a separate concern.

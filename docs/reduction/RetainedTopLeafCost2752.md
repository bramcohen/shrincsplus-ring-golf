# Two intervals for the retained HT3 leaf header

For topTipLayout fix f < 412. Let j be the physical leaf index.
If f < 312, then j = f + 512 lies in [512,824). Its binary logarithm
is 9, hence the frame origin is 512. Both the natural leaf number
and the word computed by subtracting the origin equal f.
Otherwise j = f + 100 lies in [412,512). The natural leaf number
subtracts 100. The word calculation adds the 64-bit negation of
100 and gives the same result modulo 2^64.

In both cases j is at least 412, so the frame uses its leaf header.
The low 16 bits are 0x3100. This is 256 + 3 times 4096, and it
fits below the shift of f by 16. The OR is therefore addition,
which gives topBase f. This replaces 412 closed checks in
SignLogRetainedTopInput2752 by two interval proofs and a shared
packing identity. The actual memory effect requires queue data.

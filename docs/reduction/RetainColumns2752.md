# Sparse columns for the forward walk at 2,752

For each source and each allowed n, enumerate early counts e from
zero through n and emit the normalized row key and e with weight
M(e+(q+1)(n-e)). Omit zero weights. Do this before multiplying by the
source mass. At most (q+1)(q+2)/2 digit reads per source are required,
435 at q=28, with fewer reads when k+x is positive.

The bundle cell value multiplies the digit by the group price because
the row length is n+1. Its guard on k+x+n agrees with that of the
original vector cost. The normalized key identity recovers groupAt.
Summing over e and applying the packed row cost identity proves the
valuation equality when each incoming digit fits 590 bits. Ordinary
inputs use the original small theorem on valid states. The fresh
inputs are remainders modulo 2^slots, so slots at most 590 suffices.

# Share 89-bit fees inside the retained arithmetic input

W19.23 covers exactly the 612 consecutive Raw definitions in
Uniform2752RetainedArithmeticData at b24ab5a60. It requires
that supplier outside S. Preserve the 59 preceding front
definitions and all downstream proofs. The dictionary is local
to generation of the declarations. No runtime lookup enters
the proposition or the machine.

## Encoding and recovery

Use the endpoint order 1,2,3,4,5,8,13,20,33. Within each endpoint
use j from 0 to 35, false before true, skipping true for j < 4.
This gives 36 + 32 rows per endpoint. Scan the 44 fee fields
in increasing order within each row. Store a fee at its first
occurrence, assigning indices from zero. There are 14154 entries,
so every index fits 14 bits. Include zero and the possible
endpoint 2^88 as ordinary values where encountered.

For blocks A, guards G, front suffix F and dictionary indices
D_i, the row word is

    A + 2^308 G + 2^324 F + ∑_{i<44} 2^(330+14i) D_i.

The pilot checks A < 2^308, G < 2^16 and F < 59. Together with
the index bounds this gives disjoint fields of total width 946.
Store first the 89-bit dictionary and then the 946-bit words in
chunks of at most 128 entries each. Place entry zero at the low
end, zero pad on the high end to a multiple of 32 bits, and use
Python b85 on the little-endian bytes.

Division by the first power of two in a field discards precisely
the lower fields, whose sum is strictly smaller. Reduction modulo
the field radix removes the higher fields. This applies first
to entries in the chunk and again to the fields of a word.
Maintain the invariant that every visited fee's index resolves
to that exact fee. A hit preserves the array and a miss appends
at its previous length, preserving all earlier resolutions.
Thus the price reconstructed by summing the resolved fields
times 2^(89i) is the original price modulo 2^3916. The pilot
checks the high remainder vanishes for every row. This proves
equality of all three whole numerals, including the parts that
an out-of-range read might inspect. Restore the front identifier
with suffix F and emit the original Raw constructors. Retain
both quote checks and the original validity and certificate
checks. No property of a feasible price is assumed by the codec.

## Pilot and scope

Run scripts/ReaderFeeWords2752.py. It reproduces all 612 source
lines exactly, including names and LF. The 111 dictionary chunks
and five record chunks occupy 287411 B including one LF each.
Their SHA256 in that order is
8a998edd31f2369035100ee459af67ba218dcd61a7a81764e0c9c2e9075a74d1.

Against 676850 B this saves 389439 B gross. Allow 19439 B for
the generator, wrapper syntax, and imports. Model 370000 B net
savings at 0 μG and +40 CPU seconds, about 65 ms per generated
definition. Measure elaboration and peak memory before adoption.
Keep direct literals to buy back the generation time if needed.

This excludes W19.20 and W19.22 tree lines, W19.18 front words,
the donor and selection tables and the proof declarations.
Do not add a second saving for regenerating or eliminating these
same 612 rows. With W19.20 and W19.22 the conditional module
estimate becomes 5239877 − 2300000 − 380000 − 370000 = 2189877 B.

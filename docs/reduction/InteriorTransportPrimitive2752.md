# Primitive transport operations

## Approach

Keep the table invariant and all existing proof interfaces.
Replace the arithmetic underlying the short and delayed
packed maxima by explicit Nat operations, then compare the
cost of all 36 table rows and the complete rates computation.
The test input is the first band of InteriorSlotState2752.

## Estimate before Lean

The finish and slot probes give an incremental cost near
0.9 seconds for the literal table calculation. The forward
computation takes 5 seconds including the selection of 36
vectors, 44 charge rows and 194 additional outputs. There
are 108 short maximum evaluations, each over 32 operands,
and 216 delayed maximum evaluations, each over eight
operands. They account for 5184 scalar multiplications and
additions and 1152 packed halving operations. The target is
a factor two on table construction, about 0.45 seconds on
the whole pass. If timings do not improve, keep the existing
code and use the experiment to identify what dominates.

## Math for the proof

For each pair replace the overloaded operations in the
formula by direct addition, subtraction, bitwise conjunction
and shift, in precisely the same order. At width 47 the
low field has 47 data bits with one guard bit. The first
half has n fields, so splitting at 48n bits with remainder
and shift gives exactly the arguments of half 47 n.
Retain stripe 48 n and the same guard scale. The result
of each half is definitionally equal. Unroll the six,
three, two and one stages of reduce 47 1 at exponents
6,3,2,1. Their intermediate lane counts are respectively
32 through 1, 4 through 1, 2 through 1 and 1. The selected
field is the remainder modulo 2^48 because the index is zero.
For other exponents fall back to reduce itself.
For dot, recurse in lockstep on the two lists, returning
zero when either ends. The primitive form agrees by induction
on the first list and case split on the second. The bound
checks and uncompressed fallback are unchanged.

## Four chunks

The primitive operations alone give a modest saving on the
first band. The 36 short triples went from 602 to 513 ms.
The delayed rows went from 180 to 141 ms. Most short time
therefore remains.

For an ordinary site s define aᵢ = source v s (10+i) for
i = 0 through 3, dropping two initial entries in each row.
Check once per row that the result has length eight and every
entry is below 2^32. Otherwise use the original triple.
Split colN into four chunks of length eight, verifying each
length and their concatenation once. Compute the four dot
products zᵢ of these chunks with the corresponding row.
At the exact lengths, dot distributes over simultaneous
concatenation by induction on the first left list. A disabled
row becomes eight zeros and hence has zero dot product.
Therefore for each of the three choices of block masks
the full dot equals the sum of those zᵢ whose pick test
selects the row. The length bound 32 and the scalar input
test of run now hold by the four row tests. Apply reduceN
with depth six to the three sums. This shares four row
checks and four dot products across all three mask choices
instead of checking 96 scalar operands and computing 96
products independently. The check still admits arbitrary
donor lists through the fallback.

# Owner join headers at the first seek

The Inner witness at depth argument zero in Ready.innerAt does
not imply the tag test. At j=4 its header implication has premise
0=1. Replacing the dword at framePtr 4+32 by zero leaves the
modulus and parent/child links alone and violates the required
residue 1536. This is a counterexample to projection from that
field, not to initialization. Retain the actual row trace while
establishing the initial counter in A5OwnerCounters.

For the row starting at i, with d remaining rows including the
last leaf row after it, define

    base d = 0x10000000*(d-1) + 0x600
    code d k = base d + k*0x10000

as 64-bit words. Check the symbolic setup in LogRows.rows for
each of the three heights. At every internal row it puts base d
in x18 and 0x10000 in x19. The loop test leaves both registers
unchanged. In the body, the store at +32 uses the old x18, then
the addition updates x18 by x19, preserving x19. This check
uses the same inner.res as Effect.innerFields. The tag is
code d k modulo 4096, always 1536 because 4096 divides 2^64
and both nonconstant coefficients.

Induct on RowTrace with k less than the remaining frame count.
For the first frame transport the store through the check and
the later Prior. For the successor, recurse with one fewer
frame and the incremented x18. Equivalently the row result
is the starting x18 plus atByte (k*65536). The successor case
uses associativity and BitVec.ofNat_add.

For the outer recursion use RowsTrace and Schedule. The two
per-height symbolic facts are required only for i < h.count.
If j < 2*i, use offset j-i and carry the result over the
remaining rows with Prior. Otherwise continue at 2*i with one
fewer row. The empty case requires h.count ≤ i. This yields a
canonical word for every internal frame, based only on height
and frame number, and the low twelve bits above. The clear of
the two head arrays is above the frame region, hence preserves
all these header words. The same_end comparison with the
actual dispatch execution now supplies headers alongside the
counter. Thread these through seekQuiet and TracedSearch into
Front. InitialPair already gives packet position equality and
the two halves of the limit/modulus field via limits and
divisors, so the header result is the new installation fact.

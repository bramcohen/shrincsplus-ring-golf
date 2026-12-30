# Clearing the indexed child heads

## Approach

Use the twelve instruction words at 0x3be8 as an image-independent
placement hypothesis. The first five instructions set the veto to
zero and load two array bases through the first child. Six instructions
per turn clear both arrays. The final return follows the saved link.

## Estimate

Each 512-byte array holds 128 four-byte head pointers. Each aligned
eight-byte store clears two consecutive heads. Exactly 64 turns are
needed, for 390 ordinary instructions and cycles, no hash. Together
with the jump that replaces the old veto reset this adds 390 cycles
to initialization.

## Proof

After i turns the pointers are the starting bases plus 8i and the
counter is 64 − i. Every word with index below i is zero in both
arrays and every address outside the two prefixes retains its initial
value. A turn writes zero at index i of both arrays. Even if two target
addresses were equal the later store would preserve the earlier zero.
The two increments advance the pointers and the branch tests the
decremented counter. Only turn 64 falls through. This establishes
the result for arbitrary prior contents, with the rest of memory and
all registers except the pointers, counter and veto unchanged.

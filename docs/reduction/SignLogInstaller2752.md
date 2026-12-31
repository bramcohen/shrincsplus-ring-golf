# Initializing lower heaps with the revised capacities

## Approach

Use the lower frame proofs from SignLowerRows, SignLowerInstall,
SignLowerLinks and SignLowerFrames at 2,752. Retain their register
results, pointer conventions and link words. Change the two HT0 row
capacities and recheck selection, packing and the heap invariant on
an isolated instruction list. Transfer the run with SignLogSlice2752.
The caller supplies placement of the list, so updates outside the
installer need no changes to this proof.

## Estimate

The starts are 0x3780, 0x4224 and 0x4d50. The respective installers
cover 117, 129 and 119 words. The only changed immediates are the two
HT0 additions at 0x37d0 and 0x37e8. They add signed offsets to 0x3000
and 0x1000 to get 11800 and 2540. The HT0 end pointer grows by
72 × (2 × 1189 + 4 × 110) = 202896 bytes. Control flow and the bound
of 13 + 74 per nonzero frame (13 once per tree) stay the same.

## Proof

Select the first strict upper bound on the heap index. Each test is
two instructions, and the selected body uses at most four. Check the
two results against the row schedule including the changed limbs.
A frame holds packed addresses and counts. Increment the list pointer
twice by 32 times capacity and twice by four times capacity. Keep
the old halfword dependencies in the field formula. The frame loop
retains every earlier frame and every word outside the growing interval.
At the seek entry this gives the heap, stack and control registers.
The proof ends at that entry and makes no claim about the number of
comparisons in a later search.

## List arena and first seek

For the simultaneous bound on all three layers split the original
first eight rows at four. Bound the first four capacities by 11800 and
the next four by 2540. Up to indices 8, 32, 128 and 512 this gives
57360, 87360, 120960 and 161280 slots. The final slope of nine brings
the total at 1984 to 174528. Starting at 0xc0000 and using 72 bytes per
slot keeps each list endpoint below 0xfcf000 and aligned to eight bytes.
This proves that comparisons against the packed limit do not wrap.

Apply the shared initial-root proof to the seek block by itself.
Starting with index two, each visit reads an empty frame with room,
so its branch depends only on the child pointer. Each internal visit
costs 18 instructions including the descent to the left child. There
are eight such visits for HT0 and HT2, nine for HT1. The last visit
costs six instructions and branches to the first tip at word 65.
Require placement only of the relevant seek block, and check the stop
predicate against its whole byte span before transferring execution.
The initial root costs 13 instructions and preserves the installed heap.
The visited frames have indices 2, 4, 8 and so on up to the first tip.

The independent checker interprets the emitted instructions from the
start of frame setup to the first tip, with no preloaded heap entries.
It checks every 32-bit load and all frame boundaries. It takes the list
cursor from x9 on first arrival at the seek entry. Subsequent child
selection reuses x9.

| Layer | Frames | Instructions | Cycles | Arena end |
| --- | ---: | ---: | ---: | --- |
| HT0 | 1023 | 60578 | 62114 | 0x77e980 |
| HT1 | 1983 | 126661 | 129637 | 0x7b8880 |
| HT2 | 1023 | 61601 | 63137 | 0x7b0840 |

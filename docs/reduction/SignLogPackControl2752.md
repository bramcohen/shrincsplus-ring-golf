# Transport of the 2,752-byte pack routine

## Approach

Reuse the verified instruction paths of SignPackRun for the code shared
by both signers. Check control flow of the pack routine on the image.
The comparison uses only ordinary instructions in a contiguous region.
It does not assume anything about the values copied by the routine.

## Estimate

There are 492 instructions from 0x621c up to 0x69cc. The pack call to
its final status check uses at most 79417 + 1018 + 2 = 80437 steps.
Including the successful check and pending halt gives at most 80441.
This is an instruction allowance, independent of the number of HASH
calls in the earlier owner work.

## Proof

The link in x1 is 0x74ac. For PCs at or beyond the digit routine entry
0x68e4 keep the masked x31 inside the earlier main routine. Check every
branch successor. A call to the digit routine installs its own return
address. Other arithmetic and memory operations leave both links alone.
The indirect jumps use x1 at the two pack returns and x31 at the digit
return. Thus each step remains in the strip or returns to 0x74ac.

Neither stop PC of the log owner is in the strip. A path ending at
0x74ac cannot visit that PC earlier. From there the old image finishes
with a fixed exit and cost after four or five instructions. Running
through a nonempty ordinary path back to the same PC would give the
same exit with a strictly greater cost. This excludes the earlier
return, so every step transfers to the stopped interpreter. The
terminal comparison of SignLogAgreement2752 then applies.

## Valid inputs

Use SignPackValid.body separately on each state after loading its
profile. Validity is local to each state. It gives the successful
branch through all 180 digits, a preserved return link and at most
79415 steps. Carry out the high-byte transfer and the two-instruction
accept return on that same state. Transport this complete path by the
strip argument. Both executions therefore arrive at the pack status
test with nonzero x10, even if the profiles and stored fields differ.
No compatibility hypothesis on the two sets of pack bytes is needed
to compare the terminal instruction and registers.

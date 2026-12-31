# A local code block for stopped ordinary proofs

## Approach

Run the block on an auxiliary image. Put zero instruction words before
the block and end the image at its last word. A successful ordinary
execution must fetch inside the block at every step, even if the last
instruction branches outside it. This allows the destination to sit
inside a different routine.

## Estimate

A block needs one copy of its instruction list in the proof. The argument
is independent of how many times the execution visits an instruction.
For the three lower heap installers the respective block sizes are 117,
129 and 119 words. The endpoints are the three seek entries.

## Proof

At a successful fetch the offset is in range. An offset in the padding
would decode zero, which fails. Subtract the padding length to get the
word index. The containing image has this exact word by the prefix in
the code placement hypothesis. Alignment converts the index back to the
half-open byte interval of the block. The stopped proof now follows by
induction on ordinary steps for every stop predicate disjoint from the
interval. The result remembers both the instruction count and cycles.

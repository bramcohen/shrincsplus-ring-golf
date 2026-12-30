# Moving scan guard at 2,752

## Approach

Use the exit and restore code windows as hypotheses on the image.
Both skip paths and the resumed paid path reach the same unsigned
branch at 0x1368. The scan register, not the saved counter in memory,
determines the next position.

## Estimate

The direct skip takes two ordinary instructions and the restored
path takes seven. The common rejection takes three and hashes nothing.

## Proof

When j < 15 the value 2²⁵ − 2²¹ j is positive. It and any advanced
index at most 2²⁵ fit in 64 bits. The unsigned test therefore implements
the activity predicate, including equality and strict overshoot.
Only the direct skip adds one to the index. At the shared rejection
load the stop mode and failure status then use the terminal ECALL rule.

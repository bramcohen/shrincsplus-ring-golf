# Route frames and the nine-instruction refusal return

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

Use the lower route frame with the saved path and the 27 log
words as its extra region. For a refusal, stop at the return
test and execute the existing refusal trace before applying the
ordinary failure-prefix argument.

## Estimate

Reserve 54 instructions at the refusal test. Nine instructions
reach the failure PC with memory unchanged. The direct handler
and restore need at most 45 more.

## Proof

Retry words, both bitmaps, counters and the packed place are
already part of the route frame. The extra region provides the
log and saved path words. The refusal trace keeps the stack and
all memory, so the same equalities hold at the failure PC. Case
analysis on the six refusal rows identifies the failed stage.
Compose the nine instructions with the incoming exit link and
use the saved HT2 resumption proof.

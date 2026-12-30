# From a failed stage or refusal to the next live scan

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

At the failure site retain the saved retry words, the paid slot
count, the next salt counter and both history representations.
Use the stage-specific writer followed by the continuing retry.

## Estimate

A direct failure takes at most 13 + 32 = 45 instructions. The
refusal handler takes at most 9 + 13 + 32 = 54. Both bounds
include the restore and salt test.

## Proof

The write region lies between the start of the first bitmap and
the end of the second bitmap band. The log is inside this band.
The two counters and all saved retry words lie outside. Thus the
writer maintains their values and prepends precisely the required
failure to the two representations. The live state's slot equality
provides room. Compose the writer's instruction trace with the
32-instruction exit transfer at the retry join.

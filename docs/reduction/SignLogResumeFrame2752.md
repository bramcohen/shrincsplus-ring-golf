# Transporting the retry data from HT2

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

At HT2 recover the paid and salt counters from the decoder. Use
the HT3 frame to transport the saved coordinates and bitmaps, and
the entry log invariant for the failure log.

## Estimate

The transport requires no additional instructions. The input
path is measured by its exit link, and the suffix adds at most
45 instructions on a direct failure or 54 on a refusal.

## Proof

The two counters and both saved bitmap addresses and mask are
protected HT3 words. The physical entry retains the original
retry words and the bitmap read from the live state. Between HT2
and the failure handler, require equality on these words, both
history tables and the log, with the stack restored. Preserve the
packed place for lower rows. The handler proofs then transfer the
exit through the writer and the retry join.

# Continuing a failure from the physical HT2 entry

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

Stop the physical path at the stage's failure PC. Require its
exit link, preservation of the retry frame and saved path, and
room for the writer and restore. The selected stage determines
the handler, so no extra saved-coordinate premise is needed.

## Estimate

The total allowance is the path's prefix bound plus 45
instructions. Only the nonfinal case requires this witness.

## Proof

Recover the retry data and failure argument from the HT2 entry.
The handler writes for at most 13 instructions, changing only the
two bitmaps and failure log. The saved records and path table lie
outside that region. Transfer the data to the join and apply the
32-instruction saved restore. Compose both links with the prefix.

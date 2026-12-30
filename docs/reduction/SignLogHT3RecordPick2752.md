# Recover both source pointers at a pending match

## Approach

Read the selected child frames from the orientation of the row.
Prove membership of the draw and the matching partner separately,
then read back the two source registers.

## Estimate

The draw displacement is 32 times half of STEP rounded down.
With STEP below 2,984 there is no 64-bit wrap. A matching partner
is strictly below the clipped end, hence strictly below COMPLETE.

## Proof

The draw is in range because the long branch was skipped. The
partner starts on its list grid and moves by a multiple of 32.
Use the integral counts on completed frames to include the last
32 bytes of either slot. The low bit of STEP orders the two
registers. The cursor store leaves the child headers unchanged.

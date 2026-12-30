# Composing lower paths up to a retry cut

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

Package the instruction exit link and the shared lower frame
for one segment. Compose segments in program order. At a failure
accept any of the three physical stopping points with their
respective remaining allowances.

## Estimate

The handler needs 45 instructions at its entry, 49 at the
zero-status caller and 54 at the refusal test. The prefix length
is added once, including all successful earlier stages.

## Proof

Compose exit links and memory equality pointwise. For a direct
handler apply the lower-frame failure proof. For an earlier stop
use the zero-status or refusal result. Each branch supplies
the same failure prefix, so no later visit is required.

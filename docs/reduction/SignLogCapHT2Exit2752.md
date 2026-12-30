# HT2 result to HT1 or retry at 2,752

## Approach

From the HT2 report split on its three allowed return codes.
The path proof supplies the successful handoff. The caller and
failure proofs supply retry or termination for the other codes.

## Estimate

HT2 depth is eight. The path bound is
699 × 8 + 688 + 566 + 4 = 6,850 ordinary cycles. A failed
caller uses at most 54. The exit therefore fits 6,850 with no
additional hash. This leaves 3,075,642 cycles of the 3,082,492
allowance for the prefix.

## Proof

The successful result reaches a request at the HT1 launch.
A failed caller produces the cut at the incremented index and
paid count, or closes execution. Weaken the shorter branch and
inject the two postconditions into a disjunction. Compose with
the builder and search using the unique reported state.

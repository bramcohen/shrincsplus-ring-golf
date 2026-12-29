# From directory insertion to a root arrival

## Approach

At the returned child, use the opposite directory to obtain the selected
bucket, its loaded entries and the partner trees. Keep both updated
directories at the end of every completed scan.

## Estimate

With a bucket of at most 256 records the scan portion consumes at most
15 + 38 times 256 + 18 = 9761 traversal steps in addition to callbacks.
Insertion including the END store costs at most 2571. Together the two
reservations add to 12332. The finite check includes empty buckets.

## Proof

Rewrite the incoming address by its index, use the resident bank for
the initial scan, and pass both banks through the boundary using the
fixed memory guarantees. The residual invariant need only be proved
given the two transported banks.

## Lean

SignLogCapBankArrival2752 discharges the directory part of Arrival.
It assumes the control and opening context after the child returns.

# Two skip continuations at 2,752

## Approach

Normalize the register frame at the old index, then recover the
new index separately. Both direct and restored skips end at the
same activity test. Carry the physical history through both paths.

## Estimate

There are no extra hashes. The two direct steps and the seven
restore steps both fit the remaining allowance of the scan.

## Proof

A frame relative to the old index preserves the message, seed,
marks, table addresses and limit. Restore the three index constants
in the history case. Transfer the persistent memory using addresses
outside the header and answer. The row, pair and log addresses lie
above this interval. Reinstall the incremented index, then branch
on activity. The saved memory counter need not be current.

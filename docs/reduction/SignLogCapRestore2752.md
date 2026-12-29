# Restoring the scan invariant at 2,752

## Approach

After a handler use the saved counters and the persistent words
to rebuild the active scan. Keep the changed limit register separate
from the message header, which has the same six stores as before.

## Estimate

There is no additional execution cost beyond the 37-instruction
retry. Only the 64-byte header can change in memory during reentry.

## Proof

Compare the post-restore memory projection with the old straight-line
header writes. The helper and new slot test affect only registers.
Use the restored PAID, row and pair tables, log and saved path via
the memory frame. The helper gives x26 on the continuing branch.
The inactive branch needs no restored-state witness.

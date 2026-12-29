# Entering the first 2,752 failure-log scan

## Approach

Factor startup at the shared restore entry 0x11cc, after the two seed
saves. Use the concrete instructions in the failure-log image for the
last part. No paid-slot check or retry increment precedes this restore.

## Estimate

The packet setup takes 21 ordinary instructions. The target register
restore and salt test take seven more. The total is exactly 28 and
uses no hash calls. Thus any prefix reaching 0x11cc with b steps
available in its bound needs b + 28 steps through the first scan.

## Proof

Start with the state pointer, zero PAID, counter and failure-log count,
the saved seed, the original message words, lookup table and retained
top tokens. The protected-table invariant need only hold for the empty
history after the scratch writes. The resume block reloads counter zero
and the salt limit. The branch at the end of restore therefore selects
0x1238. Use ResumeData.live for the header, registers and protected
tables. The log count is outside the rewritten packet and remains zero,
so logInv_nil supplies the remaining conjunct of Live'. The tape
invariant is empty because no salt has yet been consumed.

Transfer exits across these 28 instructions and compose with the
prefix link. The mark gate identifies the retained pair. A stopped run
from the loader to the restore point still has to establish the frame,
the saved tokens of that pair, and the prefix step bound.

## Lean

SignLogBoot2752 proves BootFrame.live and boot_link on the submitted image.

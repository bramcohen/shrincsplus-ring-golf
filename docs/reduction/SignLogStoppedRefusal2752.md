# Refusal before caller dispatch

## Approach

At the status-four test, use the row's stop predicate throughout the
local return and the caller dispatch. The local miss sets the status to
zero and returns to the caller stored in the control block.

## Estimate

Two instructions enter the miss block, three return, and four dispatch.
The endpoint takes nine instructions from the test.

## Proof

Check the two test addresses and three miss addresses against the row's
stops. Use the subtraction and branch on equality to skip to the local
miss. At the miss, zero the status, load the saved return address, and
execute the return. Compose the resulting prefix with the zero-status
dispatch. The stack register and all memory remain unchanged.

# Completing one batch with the record invariant

## Approach

Use the actual batch trace and the fixed allocation of each of
frames two through five. Transfer the child array facts from
the input and record bank into the link history.

## Estimate

The frame index determines the writable region. All header
addresses are below 0xc0000. The last pointer array ends at
0x1ef860, below the next deeper allocation and caller data at
0xff6000.

## Proof

Use Batch.memory outside the packet, active header and allocation.
Batch.unchanged covers individual header fields. END advances by
32 times the block count. COMPLETE is the original END, so it
does not exceed the new END. The output stores exactly the pointers
to surviving records. Apply the transport theorem to discharge
all other frames.

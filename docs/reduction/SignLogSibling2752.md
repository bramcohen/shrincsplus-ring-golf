# Moving from the first lower record to its sibling

## Approach

Use the existing lower descent predicate, which describes a fixed
state's headers and the child selected at each step. Check its visits
and joins on the isolated seek code. Read the initial headers from
the new heap, retaining the new list bounds.

## Estimate

From word 18 of seek, the parent has no partner entries and is at
step zero. It takes 21 instructions to resume with step one, then
18 to visit the parent and descend to the right, and six to reach the
adjacent tip. The only write in these 45 instructions is to the
parent step and cursor word. No hash is issued.

## Proof

The saved 32-byte record and updated frame end leave the parent and
sibling headers untouched. The parent's left pointer targets the first
tip. The low bit of its new step selects the adjacent 64-byte frame.
The word at byte 40 selects the next triple at 0x80048. Its list is
still empty. Apply the local block transfer to obtain the stopped
prefix with these facts in the containing image.

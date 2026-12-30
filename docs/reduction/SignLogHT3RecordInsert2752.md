# Record links at a pending insertion

## Approach

Identify START and END with the two halves of the active header.
Use the matched-handler table and the two source registers to
extend the record invariant before the next pending row.

## Estimate

Exactly one new record of 32 bytes is appended. An old link is
at offset 16, while either twin flag update is at offset 24.

## Proof

Apply the retained-link calculation from HT3LoopRecordLinks2752.
For an index equal to the former length read both new links from
Inserted.fields. Each source address fits 32 bits by its membership
in a live list. Transport both child memberships through growth.

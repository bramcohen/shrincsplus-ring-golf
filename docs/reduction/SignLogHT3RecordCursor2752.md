# Record preservation across seek and cursor instructions

## Approach

Carry the live lists through a read-only segment and through the
single store to STEP and CUR. Isolate the new grid condition for
the active row.

## Estimate

The sole changed address is frame j plus 24 for j from two to
four. This is above the low caller areas and below all lists.

## Proof

The doubleword is distinct from every START and END, and from
the corresponding row fields of the other frames. Equality at
all list addresses preserves the existing link words. Apply the
pending transport with the new cursor grid condition.

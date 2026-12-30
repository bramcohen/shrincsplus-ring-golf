# Keeping the tag of a newly inserted record

## Approach

Read the dispatched tag from the first four bytes of the last word of a
new record. Classify the link store by head or terminal. The selected
terminal differs from the new record's own link by the pending-node test.

## Estimate

A head store is disjoint from all records. A terminal store can touch the
last word of a record in the pool only when its base equals that record's
base. The finite check tests adjacent entries in all eight alignments
modulo 64 and includes the forbidden self-link as a negative control.

## Proof

For an old terminal the aligned address is its base plus 24. Equality of
this address with the new last word implies equality of bases, contrary
to the pending-node inequality. Both types of link store also avoid
payload words. The second store targets the low frame. Transport the
new label and its tag through both writes.

## Lean

SignLogCapNewTag2752 takes the tag value at insertion as input. It proves
preservation, leaving the arithmetic of generating that tag to the child.

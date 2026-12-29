# Both directories after the child returns

## Approach

Recover the two directory pointers in the child frames after setting END.
This makes the extended directory and its unchanged partner available to
the next scan with their tree and allocation facts intact.

## Estimate

There are four orientations of the frame being read and the frame being
written. Each directory pointer is in a different aligned word from either
END, below every possible link store. The finite check also covers the
128 possible changes of terminal pointer.

## Proof

The high store is confined to a link cell. The low store touches the first
word of the selected frame. Rewrite each directory pointer at offset eight
through both. Transport the forest by the tree frame lemma, using the new
entry's allocation for the new terminal link at offset 28.

## Lean

SignLogCapReplant2752 accepts the banks returned by Bank.dual. Its input
includes the new entry tree, which must come from the child calculation.

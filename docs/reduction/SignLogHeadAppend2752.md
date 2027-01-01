# Appending a record at a bucket link

## Approach

Isolate the shared routine beginning at 0x3c78. Its input cursor names
a four-byte link slot and holds the pointer read from it. Model the
remaining chain as a list of nonzero record addresses ending in an
explicit terminal slot. Use a variable number of remaining comparisons.
The caller enters with 256.

## Estimate

Each unequal comparison costs eight or ten ordinary instructions.
The final unequal comparison at the cap omits the three instructions
which would fetch the next link. A null link costs three instructions,
including the return. The worst bound with r positive comparisons left
is 10r. The register used for the remaining count decreases only after
an unequal comparison. The routine makes no hash calls.

## Proof

A null pointer branches directly to the final store. A nonzero pointer
causes the low limb to be loaded, followed by the high limb only when
the low limb agrees. A full match exits at the miss link with no store.
Otherwise decrement the counter. Zero exits at the same miss link.
With positive remaining credit load the next pointer from offset 28
and advance the cursor to that slot. Both limbs of the pending record,
its address and the return link are unchanged, and memory is unchanged.
Induct on the remaining list. The only store is to its terminal link
and occurs exactly when the list has length below the original credit
and all comparisons differ. Keep the two return offsets distinct so
that callers can compose the saved and miss paths separately.

## Chain after the store

A nonterminal link cannot be the final slot. Its contents are nonzero,
whereas the final slot contains zero. This suffices to transport every
earlier link through the four-byte store, including the other half of
the same doubleword. The new record must have a representable nonzero
address, a zero link and that link distinct from the insertion slot.
The chain now ends at the new record's link. No separate disjointness
hypothesis for earlier slots is used.

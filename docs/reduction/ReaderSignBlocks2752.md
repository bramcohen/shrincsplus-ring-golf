# Share equal signing instruction blocks

At bc64d9474 the two-root unredirected closure includes SignImage2752
and SignLogCode2752. The payload already shares its definition.
There is also an exact 86-block overlap in the two code lists.

Take the source after the first def code declaration and before the
next def. Extract each 0x followed by 512 hexadecimal digits, in order.
The 124 full blocks of the old code and 125 of the new agree at 86
common indices. Keep both short tails, every differing block and
the extra full block unchanged. Enumerate the equal indices in order
starting from zero. At index number NN insert before Signer.code

    abbrev blkNN : Nat := L

where L is that common literal and NN has two decimal digits.
Replace that one list entry by blkNN in Signer and by Signer.blkNN
in SignerLog. No changes to block construction, sequence, counts,
word extraction or image pairing. Delta reduction restores both
original Nat lists by reflexivity, so both original code terms
and images agree definitionally at every position. This does not
rely on an instruction digest, the list of changed words or a
specification of the meaning of the instructions. Existing proofs
still apply to the exact resulting terms, subject to resource checks.

Each pair formerly cost twice 514 bytes. The replacement uses one
514-byte literal and 40 bytes for the declaration shell, line feed
and two references. Thus 86 times 474 = 40764 bytes saved. Check
each generated replacement by expanding its single declaration
and comparing the lists before submitting the images and consumers
to the queue. Recheck metaprograms inspecting expression syntax
and regenerate this sharing after any image change.

| Direction | Δ μG | Δ B | Δ CPU s | Risk |
|---|---:|---:|---:|---|
| spend | 0 | −40764 | 0 modeled | medium |

Only count on a manifest retaining both uncompressed instruction
lists. Additional unfolding in image consumers may cost time.
No timing benefit is assumed. If this exceeds the time budget,
retain the original representations.

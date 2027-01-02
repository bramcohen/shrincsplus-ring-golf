# The actual pending root child before the indexed helper

Take j = 2 or 3. Limit agreement and room again supply tables,
but here retain a separate root word invariant
word s (framePtr 1) 12 = divisor 128. It is true initially by
Ready.innerAt at 1, since the first row modulus is 128 at all
three heights. Transfer.divisor preserves it. Layout.parent
then reads the root, and Table can use 128 on each lane by
replacing fit and modEq. Equality of two unspecified moduli
alone would not justify a Fin 128 index.

Use OwnerPair.atInsert, stopping at seek+528 after 42
instructions including the one matched request. The result
mentions Fresh and Receipt on oldNext l w. This state changes
only x16 and PC. Recover the actual x16 separately using
atInsert's residue equality. By residue_eq its natural value
is a.toNat modulo 2^120 modulo 128. This is exactly the low
64-bit limb modulo 128 as 128 divides both powers of two.
Choose rootTag of that limb as the common index.

Unpack Fresh.saved into the parsed reply and the store Entry.
The intermediate slot is the original slot. Thus at w the four
dwords at END are low and high, the two ordered pointers packed
at +16, and residue and zero packed at +24. The halves lemma
reads these at offsets 16,20,24,28. In particular the pointer at
+28 is zero, and Tagged follows at +24. The record already has
Fit and both links. Fresh gives x8, x13, x15 and the preserved
x4 and x7. Parsed.regs and Entry.kept preserve x2, x3, x6,
x26 and all hash ports. Receipt.tree gives packet position.
Do not transfer the old image's x16 or PC.

Away from packet and pending slot use Entry.mem then Parsed.mem.
Hence all frame words survive, and the pending address is
record w j (c j) by Layout.address at equality. This gives
AtAppend. For the old occupied prefix of the same frame every
dword is below the pending slot. For other frames use spacing
as in MatchStored. The cache and copied inputs are disjoint.
Use Book.transport's cell argument on these old records only
and keep unincremented counts through the helper entry. The
fresh record stays a separate Cell until the helper links it
and the END write commits it. Both traces are bounded by 42,
and the singleton is permitted by the installed header and
packet position. A later helper failure can go directly to
Miss without committing this record.

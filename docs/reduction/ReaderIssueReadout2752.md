# Reading the two exits and publishing a root slot

This refines [ReaderIssueBuckets2752 §§3–4](ReaderIssueBuckets2752.md).

## Paid calls

Use the paid cylinder family for the active address. The `zero` fields
of `top`, `suffix`, and `branch` in ReaderRowsLog are definitionally
those of `ht2`, `ht1`, and `ht0` respectively. From the actual one exit
read out a successful cylinder and the opposite tips. At each examined
query the cylinder must agree with the installed block v. These are
positive observations. With the same t and c, `Paid.separate` excludes
the alleged zero. This uses no record of an unexamined query.

## Slot preparation and publication

For the capped signer, see branch 30b81ec54f, SignLogCode2752.lean,
SignLogHeadEntry2752.lean, SignLogHeadAppend2752.lean and
SignLogHeadExtend2752.lean. The six call sites at 0x3b88, 0x469c,
0x51a0, 0x79a8, 0x818c and 0x89f0 jump to 0x3c54. Immediately before
each call the stores at offsets 24 and 28 write the residue and clear
the next pointer at x8. The two payload words are already available.
The success store at 0x3ca0 writes only the low word of x8 through
x18. The dispatch uses a four-byte stride for the heads. These
observations apply to the capped image. They do not identify it with
the earlier uncapped SignLogImage2752.lean at 33de913e3b.

Combine preparation of a fresh slot p with publication through the
old null link d. Only the record at p, its next link at p+28 and
the link at d may change. The new slot must lie outside every old
chain. Check this along the old links, including the terminal null.
If the slot is already prepared, nullity at p+28 and inequality
with the old chain end suffice. A visit to p+28 would have stopped
there. In the general case no old value is required at p or p+28.

Induct on a chain. At its null link append if that link is d,
otherwise preserve the stop. At a nonterminal link the current
address differs from d by nullity and from p+28 by freshness. The
next address differs from p+28 as well, so its payload is unchanged.
This also shows the new terminal address is distinct from all the
old ends. Only real heads are needed. Use `Fin d` for a positive
modulus d, so a fictitious head beyond the table cannot alias a slot.

The root predicate in [ReaderShortListsLog2752 §2](ReaderShortListsLog2752.md)
is equality of the low 120 bits reduced modulo the parent modulus.
Equal residues offer a pair even if the payloads differ. The full
two-word comparison is the duplicate test within one side. R2's
`matchesAt` is an embedding, and identification with the ordered
matching prefix still uses `Reference.order`.

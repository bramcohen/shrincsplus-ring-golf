# Static owner facts at a seek and at a matched cut

At each lane carry the installed header formula, the equality
of the saved position at 0x100008 to the place position, and
the same equality at 0x2008. Between the lanes carry equality
of limitAt at every frame and equality of word 12 for every
internal frame. The latter suffices for the common table modulus
because TopHash.modulus reads precisely the high half of the
parent's word at +8. Use this projection directly in Book.tables.
The first cut follows from Front.headers, InitialPair and
SearchStart.installed. For the saved position use Ready.position
and Ready.posCopy, whose right sides are identical.

To transfer these facts it suffices to preserve the dwords at
framePtr i+8 and framePtr i+32 for every frame, and give both
successor packet positions. Their natural addresses are
0x101000 + 64*i + offset, without wrap since i < 128. They
differ from every frame base and every packed cursor by the
residue modulo 64. A deep scan has only the cursor exception.
A deep append uses WriteAt.frame, WriteAt.safe, and Stored.tree.
For a tip append the frame dwords are above the menu, below
the heap, and disjoint from the active frame base. Result.position
uses input 4320, available via OfferAt. For an empty root scan
and the advance store use OffCursor. On a rejected callback the
two dwords survive via callbackHeap, 0x100008 via the callback
frame and 0x2008 is restored from the input 0x100008 by Resume.pos.
The reload does not touch memory. Induct on Reach exactly as
for the live records, transporting the copied label region too.

Thus at a deep match the left header has residue 1536, both
headers coincide, the packet positions agree by word extensionality,
and the parent modulus agrees since 1 ≤ j/2 < h.count. These
discharge all the extra static assumptions of Sound.matchPair
and restore them at its exit. In particular no agreement is
needed on other packet words after the hash.

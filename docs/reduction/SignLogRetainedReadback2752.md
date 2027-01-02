# Recover a lower parent at a viewed slot

Use an archive for the same input I and fixed h as a realization of K.
Let t be any View of that realization. For frame j, write hdr l j for
LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j).
A Tagged slot consists of an in-bounds frame and index, its address,
and the 32-bit tag in its erased logical record. Use a logical tag so
the argument does not need to read the link word after a callback.

For every Slot l K j a with j < count l / 2, let p be Lower.children t a.
Then

    packCell t a = PathMerge.parent (h (TopHash.packet
      (mergeWords (hdr l j) I.tree (packCell t p.1,packCell t p.2))))

and the two pointers have a common tag at frames 2*j and 2*j+1.
Also, every internal Tagged slot satisfies StoredTag on packCell t a,
with modulus LogHeap.modulus l (j/2) and the natural value of its tag.

To see this, first read the two value words and the two child pointers
in the realizing state by Realizes.recs and rec_children. The view
keeps the words at offsets 0, 8 and 16. Hence each of these reads
is the corresponding projection of the erased record in K.

The tip case of Born is impossible by TipAt.tip. In the pair case,
MatchAt bounds both operand indices at the write. Their addresses
are below 2^32 by the frame capacities, so truncating and re-extending
the addresses gives the two original pointers. Extends keeps both
child cores at their original indices in K. Their tags agree by the
pending comparison at the write. Their two value words are exactly
words 2 through 5 of pairWord. Words 0 and 1 are hdr and I.tree, and
all remaining words are zero. Thus the entire pair query agrees.
The two output words in pairRec form the verifier parent after commuting
the high word fields. Finally MatchAt.pmod gives a positive modulus
and fits_of_pos bounds it by 2^19, so the residue written in the
32-bit tag is exact.

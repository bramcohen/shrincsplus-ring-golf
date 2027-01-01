# Paired quarter decisions and fills

For a common valid g, side i<2 and table index k<25, a cold half
test gives MenuMiss.Input with owner g.owner.toNat. Use Valid.half_nat
for the actual pointer and Side for the registers. The nine preparation
steps install the shifted header and zero pad, writing only 0x2000 and
0x2010. Two fronts have equal position by OfferAt, so the headers agree
and satisfy Chain.Header. Their degrees at 0 and 1 agree by applying
SameRows at byte 6 and AtSeek.digit, then using the fact that the two
addresses 5120 and 5121 lie in one aligned dword. Carry those degrees
through OwnerInputs. Carry the label equality by KeptCopy, separately
from the table in high memory.

At quarter j=0,1 read the nonce byte at 0xffb400+2k+j. The two
selectors coincide by Menu.High. Apply the load and index lemmas,
keeping the additional off-link frame visible in the symbolic result.
The index writes the selected 32 bits of the half's +48 dword. The
half is cold, so Keep.coldStore applies. At the probe the flags agree
by Paired. A hit takes two instructions, preserves memory and reaches
word 35+26j with the chosen quarter live. A miss takes those two,
one low nonce store and fourteen launch instructions before the
chain. The nonce store is on a cold quarter and off the half's link.
It yields equal low 32 bits less than five by extractWord32_replaceWord32_same.
The launch leaves memory untouched. Its x6 and x7 are the two Row2
labels at indices 2(4o+2i+j) and its successor, both below 8·count.
For each load use SameLabels at offsets 0,8,16. With equal packet
inputs and degree 1 selectors the specs agree. Chain.run now fills
the same slot in both lanes. The return link is word 35 or 61 and
therefore outside the exit windows. Done.links keeps the stored nonce
and the paired insert theorem supplies the new cache.

Retain Live and Hold across the whole decision, the updated packed
pointer word and arbitrary other live slot data. The half's flag
remains cold. After the first decision the same argument at j=1
keeps the first chosen quarter live by inclusion. Including the
one-word load and eight-word index, a quarter costs 11 instructions
on a hit and 269 on a miss. Of this cost at most 26 is fixed, and
the 243 chain instructions fit the 267 released on insertion. The
old-image proofs transfer by ownerCheck on the 72 common words at
0x6e30, stopping at the final branch or JAL of each piece. This is
valid for both nonce choices without any hypothesis on unvisited
cache bodies.

# Cold half completion with two certified quarter children

At side i and key k of an installed owner o assume the half is
absent from the shared live set L. Take the nine-word setup from
MenuMiss.Input with x8=k. Retain its frame off 0x2000 and 0x2010,
so every flag and payload survives. The common high table, degree
bytes and copied labels survive as well. Header equality follows
from the common position.

Use the paired quarter theorem first for j=0 and then j=1, with the
two common bounded table nonces. Hold moves the Live state from
word 9 to 35 to 61 and its FrameAt supplies unchanged nonce and
degree bytes. Both runs now have Points at the same two quarter
addresses. Indeed, the first replaceWord32 sets the low component
to the first pointer and the second sets the high component while
preserving the low one. Each chosen quarter belongs to the final
set N by monotonicity. The half is still cold. The total instructions
for these two operations, plus credit N, are at most 52+credit L.

Use the eleven-word join from word 61. Its two 32-bit loads recover
the actual quarter addresses by Cell.load32. Memory stays unchanged.
These same loads certify both children of the new half under Meta.
Use Paired.live at both indices for the two equal root triples. The
same header, parent serial, degree byte zero and nonce zero imply
equal chain specs. Both return links are 0x6f50. Chain.run gives the
marked result after 243 instructions, preserving the pointer dword.
Paired.fill inserts exactly this half and decreases credit by 267.
The two returns have filled flags and retain Points through Done.links.

For each lane project the actual Filled result. Its register frame
combines the two Hold frames, the join, the chain and the initial
setup. FrameAt keeps the other side, not just unrelated owners. The
total instruction count C obeys C+credit(new) ≤ 72+credit(L), since
9+52+11=72 and the last chain is paid from the inserted slot. A
hit skips this entire body with unchanged credit. Neither case
requires equality of the old packed pointer dwords.

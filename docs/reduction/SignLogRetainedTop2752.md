# The terminal comparison for the same paid visit

Use the Retained visit and write r for its fourth coordinate (<412).
Let L,R be the actual two root children from x.top, truncated to 128 bits.
Let U,V be L,R in this order if r < 256 and R,L otherwise.
The key used here is evaluation of Pk.root on (L,R) under x.h.

* Top.root_small gives L,R < 131 times 2^120, hence truncation loses
  no bits. Unfold the outer root map to obtain the successful fullPass;
  fullPass_agree implies equality modulo 2^19 since this divides 2^120.
* HT3.opposite r (HT3.top r) is 16 for r below 256 and 0 otherwise.
  For r below 312 the heap index at this height is (512+r)/256,
  otherwise it is (100+r)/128. For the verifier, leafIndex is r
  below 312 and r-156 otherwise. The total right shift is 8 or 7
  respectively since profile row is zero or one. Thus the direction
  is even exactly for r below 256. The two column choices change
  neither this test nor the high sibling address.
* For word 139 the opening has no replacement. Move Front.trail
  first through the ring storage and then through Held.left. Apply
  HeadTrail.other_value using the blank pads. This reads the two
  words at 5008+opposite and 5016+opposite in d. decode_pack pulls
  them back to x.old. Keep the four quotient words from
  BootFrame.tokens at the actual pair through every PackWord frame.
  This gives the quotient of V. The existential StoredRoot in ScanAt
  alone cannot justify this step. Nodes 0 and 2^19 times 5 times 75723
  have identical token 0 but quotients 0 and 1.
* The mark equality in Retained reads the token of V at the same r.
  If the final climb reaches U, Last.ordered restores (L,R), hence
  the bound, field, mark, low and key clauses of Joined.

The independent inputs here are the preservation of the four words
from boot and the final path endpoint. The former is a frame induction
starting with BootFrame.tokens. The latter must come from the selected
HT3 creation edges.

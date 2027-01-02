# Agreement of a selected row

For tables y and z let their records use paidLeafFirst,
paidLeafNode and the empty extensions of the respective tables.
Fix an upper row, the same successful tag on both sides, and
one paidHit matching both. Then at every leaf f and nonce n the
two first slots agree. If the slot is present, the two extension
words at that query agree. At every leaf the two nodes agree.

Indeed chosenRecord_of_success returns exactly (t,r,b) on both
sides. Unfold the first projection on the chosen row. The two
firstAt expressions are now literally the same, including when
the slot is absent or out of range. If it equals some q, use
firstAt_support to recover a cell j whose query is q and whose
recorded answer is some a. Matching gives y j = a = z j, and the
cell's domain proof identifies the two extensions at q. For nodes,
unfold the projection, rewrite the successful tag, and use
nodeAt_transfer on the matching maps. For a suffix the inverse
index uses quotient and remainder by 512 with s.1 < 512.

Combine with issued_cascade, inverse_top_tag, inverse_suffix_tag
and covered_match. At every issued ring cut this identifies the
whole HT2 and HT1 rows with those of every candidate at the same
frame. For a verifier packet with these layer and tree coordinates
rewrite leaf_prescribed and split on the common slot. This proves
prescribed equality as well as node equality. It replaces both
transfer premises in leaf_transfer, even for unoccupied slots.
No assertion is made about the presence of the verifier packet
or equality of its terminal node to the verifier output.

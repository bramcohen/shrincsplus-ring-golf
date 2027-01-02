# Selecting a lower endpoint table before export

Fix a retained call and a lower layer l. Put f = row x.p l, g = f / 12,
j = f % 12. The bound routeBound gives f < leaves l. By the three layer
sizes, g < groups l and j < size l g, even in a short final group.

## Batch selection

Given Batch l h seed tree g i s t with i ≤ j < size l g, there are a and b
with ResultLeaf l h a b seed tree g j and equality of all nine triple words
for 12*g+j between t and b. Induct on Batch. In last, i+1 = size forces
j = i. In next, use induction if i < j. At equality take this result and
apply the remaining Batch.frame to each address. The address is
0x80000 + 72*(12*g+j) + 8*k for k < 9 and 12*g+j < 992, outside the
packet, endpoints and mark buffer, strictly below the next triple.

## Builder and export

For Builder h l s t qs and Shared l I t take the entry u in Builder.cut
and group g in Built.cuts. The two seed words at the group head are unchanged
from u by the prefix frame. The tree is u.x11. Apply batch selection to
Group.trace. The suffix frame Stored.word from Built.cuts identifies the
same nine words in t. Since 12*g+j=f, Shared identifies these with I.triple f.
ResultLeaf.trace ends with Dispatched whose output.words identifies each
word with the pre-export state v at LowerLeaf.source l k.

Let E(v,d,X) mean the three words at endpointAddr d and offsets 8 and 16
are the low, middle and high limbs of X (the last as a Word).
If E holds on the three columns Leaf.first (wireIndex l) + c for c = 0,1,2
and corresponding Y entries, TripleAt follows by substitution. The nine
source addresses agree by computation on l, including the extra plain chain
at HT1. The packet leaf is f by Retained.leafAt.

Thus the triples field can be discharged by the three endpoint equalities
for each such selected ResultLeaf and its pre-export state. This step does
not yet identify marks at intermediate chain positions or prove Columns.
The same state must be used for all three endpoints.

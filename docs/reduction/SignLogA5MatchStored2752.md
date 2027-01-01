# Preserving live records under a paired deep append

Use the sharper Stored and TwinSpec from SignLogHeapRuleMatch2752
on each lane. Compose OwnerMatched.insert_sharp with the owner
pair reply and the restored scan, then transport Stored over Agree.
Inserted alone gives no equality on old labels. For example with
one earlier nonmatching slot and no twin, changing just that slot's
label after the scan is outside the guarantee of Inserted.mem and
does not change the new Record, packet, registers or Twins. The
sharp theorem rules this out by retaining the exact write index.

Take the two equal requests from MatchInputs and fix their common
reply a. For i < c j, old s i is record s j i by x4, so in both
lanes it is w (A j + 32*i). Both limbs agree by Book.frames.
Therefore HT3.Matched.equal on i has the same truth value in the
two lanes. The first equal index is unique. If only one scan has
an index, the other's universal negative contradicts it. If both
have indices and one is smaller, the larger index's prior misses
contradict the smaller hit. Hence the options coincide. Stored.veto
preserves equality of x26 and Stored.newFlag sets the same bit.

Let b = A j + 32*c j. Inventory.count and x4 identify both slots
with w b. Room and alignment justify the conversions at b through
b+31. Stored.record gives both limbs and the same residue at +24
from a and m. The limbs satisfy Fit by Cached.value_parent and
Cached.parent_lt. At +16 and +20 the halves are the truncations
of the ordered pointers. Use Operands.left and right, monotonicity
of counts, and 2*j+0 = 2*j to give exactly the two Target witnesses.

The cache lies entirely below the frame. It is unchanged by
keepAway. For k different from j every occupied slot lies before
A j or at least limitAt s j by Spacing. Thus keepAway preserves
its four words. For earlier slots of j, the first three words
cannot be a +24 address by stride 32. The last word is either
unchanged in both lanes or flagged in both by Stored.twin.
The low half survives flag and the new high half is one. Thus
the old Cell fields persist with counts weakened, including both
links, and Fit is unchanged. Combine with Book.grow and Values.grow
using the two END updates. This argument concerns the ordinary
deep scan. At j = 2 or 3 the indexed append instead changes a
terminal link and needs its own statement.

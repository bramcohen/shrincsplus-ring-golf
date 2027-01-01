# When row seven is necessary (R.12.3–5)

Strengthen ReaderDeskFloor2752 and NonceJointBids2752. With P, tag,
game, atom, need and cost fixed as there, define full i on the
actual stream of copy i. Sum over the suffix only. Give each forced
route j the fee of actionTable2752 j, and each free route floorQ.
Thus this is floorQ times the count of padding and fresh unframed
asks (including Form), by the route cases. Use the exact sum in Lean.

Any feasible priced bids imply cost i ≤ full i for all copies.
Further suppose full i ≤ cost i at every missing copy (need without
terminal signal). Then simultaneous feasibility of priced bids is
equivalent to

* cost i ≤ full i on all copies, and
* Allocation with the constant row 7 and the corresponding markEdge.

No saturation is required on copies with terminal signal or without
a required mark. The allocation test uses precisely free suffix keys
with the observed answer. The affordability test always holds at 7.

Proof. Pass to the six rows by joint_bids_iff. For every table row j
either k ≤ 1 or the fee is zero. Consequently the charged fee of an
active bid at any natural balance is its table fee, including the
rejected case. Forced routes have that same fee. All table fees are
at most floorQ. Among rows 11,7,9,4,12,13 only 7 attains floorQ.
These are finite exact rational tests. The empty-target fee sum is
therefore bounded above by full and the constant row 7 realizes
full at every copy. At a missing copy the bounds coincide. If any
free suffix position had a row different from 7, strict inequality
at that position and weak inequalities at all others would give
strict inequality of sums. In particular each free key used by any
witness of markEdge on this copy has row 7.

Keep the same allocation function. Each selected edge is still an
edge since the same position is free and 7 costs one tick. At any
key with row 7 the cardinality bound is unchanged. At any other key
no answer could have been selected, hence the capacity test follows
from FitsRow.empty. This proves necessity. Conversely constant 7
satisfies smallRows, meets all the fee bounds by equality with full,
and has the stated allocation. Apply joint_bids_iff backwards.

This conditional reduction does not assert saturation on installed
copies. In particular when cost is zero a free key could use row 4
and the argument forcing row 7 does not apply.

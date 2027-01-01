# Assemble the five owner fields

W21.187 at 3af4f7ab3 specializes NonceOwnerMenu2752 to
Receipt.PaidCells. Take l.Shared r and actual AtOffer snapshots
A,B for the two receipts at the same p. Assume pick equality
and PaidVector equality on A's present ranks as in NonceOwnerBank,
TreeEq on the actual pre-offers, and the owner query equality.

Build MenuMatch with the two rank hypotheses and Shared.degrees
at the logged fronts from A.rows and B.rows. Choose o by
ownerExists on the left and transfer by Shared.row. Write u,b for
the left receipt half and quarter sides, common by Shared.turns.
Apply halfAddress at !u for the left pointer and u for the chosen
half. Use MenuMatch.half at !u and MenuMatch.quarter at u,!b and
u,b. The chosen quarter gives the ring value. The two siblings
give equal loads at offset 24. Project lo, mid and hi after
reassociating additions to offsets 24,32,40. All tip memory reads
reduce to those at the offer state by definition. The remaining
fields are Shared.ownerPath and the supplied query equality.

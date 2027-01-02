# One visible bid rule for both bills and marks (R.12.3–5)

Fix a family P of leaves indexed by tags B. Copies indexed by I
specify a tag, game, actual reader atom, rational required lower fee
and a predicate need. All carry, coin, key and panel data stay fixed.
Vary only a bid A on B × DeskKey, where DeskKey is the annotated
history and query. Require FitsRow for every key and target. This
is the priced Bid interface. The theorem does not require or infer
that these bids come from constructors of Action.

There is such a bid rule meeting the total rateSum lower bound and
the implication need → marked on every copy if and only if there is
one function r on these same visible keys into rows 11,7,9,4,12,13
such that both of the following hold.

1. The active bid at r with empty targets meets every total fee bound.
2. Allocation r (markEdge ... r) holds as in NonceMarkCapacity2752.

For necessity promote A pointwise as in NonceSixBids2752. Its
price proof is promote_ok.after, and row membership follows from
SixBids.rows. On each leaf the active bid with this row and the old
target is definitionally sixLeaf of the leaf with bid A. The latter
has a priced quote by specialization of FitsRow at the unpacked
history. Apply sixComparison from NonceSixBill2752. Its fee inequality
transfers every lower bound and its mark equivalence transfers every
needed mark. Apply fee_independent to erase the targets in the fee
inequality. Apply mark_feasible_iff to the same rows with the original
targets to obtain the allocation. All balances for those rows agree
with the empty-target run by funds_eq at every prefix up to q.

Conversely obtain a simultaneous target T by mark_feasible_iff
and use the active bid of row r and target T. It fits on every key.
Its fee equals the empty-target fee on every copy by fee_independent,
and it has the required marks by construction. The same leaf therefore
satisfies charge_bill per copy with the given lower bound and need.
The proof uses no chosen reference balances, individual step fee
bounds or hidden variables in the function domain. The existence
of a suitable six-row function for the actual installed family
remains open. The assertion concerns lower fees and positive marks.
It makes no claim of equality of the original fees after promotion.

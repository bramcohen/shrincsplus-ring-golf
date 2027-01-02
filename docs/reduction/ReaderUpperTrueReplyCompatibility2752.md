# A pointwise criterion for upper packet and endpoint compatibility

Fix a measured snapshot u, a bank cover hb, and a candidate source hash H.
Use the same raw coefficient table throughout. For each schedule class
k below total, let t_k be its true address on u.placed and let d_k be its
distinguished address. Suppose H(t_k) = u.placed(t_k) for each such k.

Compare queryList of allTrees 0 under u.placed and under mixed u.raw H.
A classified query on the first walk has a class k below total and equals
t_k by allSched_occurrence. The assumed reply equality applies there.
The other queries are coefficient requests, where placedAt shows agreement
with the raw coefficient reply in the mixed hash. By onList the two query
lists are equal, hence their kth classified addresses are equal for all k.
The candidate inverse packet is the packet of this mixed walk by
AllRow.undoPacket, so it equals u.packet on every query.

At each d_k, distinguishedAt identifies the inverse's reply with H at the
candidate mixed walk's true address. The equality of walks identifies this
address with t_k. By the premise and all_placed the resulting word is exactly
u.reference at d_k. Every valid HT3 or lower endpoint is a distinguished
address by its zero-walk occurrence and class, so this supplies every
endpoint-equality premise in the forward census theorem.

The criterion is automatic for H = u.placed. For H = u.reference it is
exactly equality of the ordinary words at the placed walk's true and
distinguished addresses. The reference hash alone does not imply this
additional coherence. This argument does not assert the reverse inclusion
of the measured census in reached places.

# Exact endpoint provenance for the placed reference

Fix a snapshot u and its bank cover hb. Let x = u.placed hb and let v be
UpperWalk.undo u.raw x D. The inverse/measurement endpoint premise holds
for this particular placed hash, even though a corresponding result for
an arbitrary reference hash would be false.

By placed_mixed_walk, queryList x (allTrees 0) is the same as the query
list of mixed u.raw x. Taking the kth classified member therefore gives
the same true packet tp k for every class, using allSched_tp. For any
k below total, distinguishedAt gives v.reference hb at d0 k as
x at the true packet of the mixed walk. Rewrite that true packet to the
one from x. The all_placed equation turns this reply into u.reference hb
at d0 k. This proves exact agreement on every distinguished word.

For an upper endpoint q_end l n i j, the zero-walk occurrence and
cls_endpoint identify the endpoint class as below total and q_end as
its d0. Hence the inverse ordinary and measured ordinary endpoint
words agree at all such endpoints. UpperWalk.recover and AllRow.undoPacket
also identify the same snapshot packet with the installed packet of this
placed hash on every query.

The placement leaves any unclassified query unchanged. Indeed its class
is none, so each step of the schedule leaves the address alone. In
particular DirectGate.Direct explicitly implies this condition. This
supplies the needed equality on direct paid reads for any investigation
of a placed-source variant, without claiming equality of the complete
hashes. The existing source chooses the unplaced hash for its top pair and
frame decoder. This note does not replace that source or establish the
normalized top-pair agreement for a placed-source variant.

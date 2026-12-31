# Transfer a reached callback to its peer

Specialize ReaderPhysicalPeer2752 at 62e02bb5d after the synthetic
launch. Use the exact fields of Live.PairedHit, without ModelRun
or a right typing hypothesis.

~~~lean
theorem Snapshot.Returns.mixedPeer {x : Paid} {a b i j : MachineState}
    {r : Snapshot x.p} (left : r.Returns i) (size : r.height = height x.p)
    (pair : Live.PairedHit x a b i j) : r.Returns j
~~~

Factor the existing left flags, links, tipChildren, observedAt
and halfAt through a ReturnView with the height and the left Done
proof. Keep OwnerView as an extra input for the last three.
The original returnRun uses this view by projecting CallbackAt.
The frame at the empty set preserves every flag, and at a singleton
it preserves the children word at offset 48. The root snapshot
and preserved pointers give the downward observation induction
as in ReaderPhysicalReturn2752.

Unpack PairedHit and identify its height with r.height using size.
Use ReturnView at the left and PeerView at the right with the
same OwnerView, paired book and roots. Compose r.Returns.flags
with the reverse left and forward right flag equivalences. At
a hot half slot use the left flag equivalence in reverse to get
the pre-callback Hot required by PeerView.links. Compose links
and ownerHalf in the same order. The two proofs of ownerHalf
start at the same left state.

Thus for any reference r with the displayed size, a left return,
hot membership equivalent to the kept set and Covered, use
Ordered.returns and Ordered.kept at the right endpoint. Apply
controlOfHot and coveredOfHot. This gives equal presence and
picks and right coverage even though the right bank is synthetic.
The separate first exit exclusion and query validation are still
needed to identify a checked result.

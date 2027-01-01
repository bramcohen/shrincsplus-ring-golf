# Tracked side reads for R.5.4.3.3.7

This refines NonceMixedPackets2752 and NonceSideReads2752. Work at
the physical height, with K M z defined by z ∈ M. Replace the right
good path for a paired operation ending with live set M by

    GoodAt p g (fun z => z ∈ M) t v n.

Keep the physical good path, Paired M, physical Growth and L ⊆ M.
For successive operations L ⊆ N ⊆ M use GoodAt.mono on the first
path along N ⊆ M, followed by GoodAt.trans. Any Listed path with
empty query list is GoodAt at every predicate by the empty list.
This is enough for both hit branches and all the framing steps.

## Inputs

TrackedSide has exactly the arguments and fields of SideReads,
but arm returns the comparison together with InsertCalls for
quarterSlot o i j n on Chain.requests g v H (serial o i j) n.
Likewise link returns the comparison and InsertCalls for halfSlot
o i k on Chain.requests g v H (parent o i) 0. KeptCopy and Growth
compose as for SideReads.move. The destination states of the calls
in the two universal fields stay fixed under this transport.

At a mixed probe take the physical history after advancing by the
incoming Growth, obtain the bounded k and square table by mixedSide,
and use the same two square-table projections as mixedReads.
Retain both components of mixedArm and mixedHalfCall. In mixedArm
the Boolean choice must also identify the quarter slot, so eliminate
the Fin 2 side before applying it. The slot components of owner and
rank reduce to the same values by proof irrelevance. Quantify over
all later growth as in ProbeReads.

## Insertions

For a cold quarter, Chain.runListed gives the exact request list.
Use the first component of arm for fillAcross and the second for
listedAt with membership in insert (quarterSlot o i j n) L. Prefix
the dry arm and turn. If already hot, the test reads no query and
the set stays L. Neither branch adds the half. Compose twice,
transporting the first quarter's membership into the final set.
For a cold half, use the two established links, cache membership and
memory/register projections from completeBorn. The second component
of link matches the listed chain at the post-setup state even though
the path starts before setup. Apply listedAt at the inserted half.
Compose after both quarters and the initial test. For a hot half
only that initial test is required. The emitted list need never be
reconstructed from an existential good path.

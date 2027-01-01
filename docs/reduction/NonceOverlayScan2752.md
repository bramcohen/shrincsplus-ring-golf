# Direct-plan stability of scheduled walk, scan and root (R.14.1, L3–L5)

Use the directPlan notation of NonceOverlayCarry2752. Write
h = ordinaryHash t, raw = t.val.2.1.1 and G for the plan gate at t,i,j.
Let g agree with h on q ∈ D outside freeP G.fams G.Δ G.sk.
No assumption about g outside D is needed. Then:

1. The query lists of allTrees 0 under mixed raw h and mixed raw g
   coincide, and UpperWalk.packet 0 is identical for these hashes.
2. The normalized scan options agree and keptScan raw h = keptScan raw g.
3. With p = (normalized raw h).getD (0,0) and p' similarly from g,
   rootCells h p = rootCells g p' and packetKey h p = packetKey g p'.

By directOffMask, Scheduled raw h g holds. mixedOnList and UpperWalk.onList
give the list equality. For a classified query of rank k, packet is the
kth classified entry of this list by allSched_tp. Both sides fix every
unclassified query. Restrict mixedOnList by firstTree for the leaves.

For the other reads set H q = G.T q on q ∈ D outside the free set, and
H q = g q everywhere else. Then Keeps G D H, and H q = h q implies
g q = h q on any q, by cases. Apply TopReplay.scanRead and rootRead to
H using attached (prepare (compiled rs Q)) sites t i j. For the former,
scanInput adds all keptScan queries to keep and fixed. For the latter,
compiled adds all three rootCells at the member signing pair to both.
By the direct source construction this pair is p even on scan failure.
Thus g agrees on the old scan queries and rootCells. extra_scan_fixed
gives both scan assertions, in particular p' = p. At the merge use
agreement there, then at repeat 0 at the old merge answer, then at
repeat 1 at the old second answer. These equations give both the set
of rootCells and the value of packetKey by expansion. This includes
the fallback pair without assuming scan success.

For g = extend D ∅ (overlay A (MemberTab.tab t) z) the hypothesis follows
by the negative branch of overlay. This compares two computations at the
original member mask. It does not identify masks of fresh rows without
the remaining menu fields and the matching correspondence.

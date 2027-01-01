# Ordered replay before selecting live rows (R.14.1, #579)

ReaderRoomMarginal2752 needs the ordered cache on all tables. The domain
of this lemma is Hash, including when no Member realizes the hash.
Use a PointOwner X with fixed seed S, start, higher, one and two of the
same types as a single row of OwnerInputs. Write

    X.table h p := Ordered.observed p (ordinaryZeros S h p) h (X.start p) (X.higher p)
    X.vector h p := Count.vectorAt p (ordinaryZeros S h p) h
    X.requests h := Ordered.cache (X.table h) (X.vector h) X.one X.two

and X.quarter h for the exact existential in orderedData with these
three substitutions. In particular use the ordinary zeros at h to
encode the packet. Specializing X at a member recovers orderedCache
and quarterExam by reduction.

Let m : Menu Supplier.Var. Say X.Fits h m if

* DirectGate.Fixed m,
* m.visits = (X.requests h).examined and m.active = (X.requests h).active,
* ∀ p, ¬ (X.requests h).active p → RecordsLeaf m p,
* ∀ x, X.quarter h x → m.examined x.

These hold for the usual compiled ordered menu by directFixed, reduction,
the right recorded disjunct and the right examination disjunct. The
conclusion pointCacheOffMask under X.Fits h m, Attached m X.seed h sk G,
Bank.book ⊆ D and ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q is

    X.table g = X.table h ∧ X.requests g = X.requests h ∧ X.quarter g = X.quarter h.

Proof. Every some result is Covered by checkedSome. At an active p
apply Ordered.rankMembers to that coverage and the visits identity.
Use the active identity at p. For QuarterCoverage feed the witness
p, active, snapshot, table equation, owner, level, bound, rank, presence
and reflexivity to the final Fits implication. Thus each present rank
is examined. Complete g by G.T on D outside freeP. This hash H satisfies
Keeps and H q = h q implies g q = h q everywhere. Now passZeros applies.
At an active p the success projection supplies a snapshot. Use passActive
on this snapshot and passExamined on each present rank. At inactive p
use passInactive with the fourth field of Fits (RecordsLeaf), obtaining
both focused and vector equalities even for failure. Unfold observed to
compare tables there. Function extensionality and PresentEq.cache_eq
finish the first two conclusions, and rewriting the existential by these
and the zeros equality gives the last one.

For offer inputs at fixed raw, obtain equal PointOwner values by
scheduled and Direct agreement, using eligiblePaid_iff_of_schedule and
offerCarryOf_congr exactly as in NonceOverlayCarry2752. The one and
two fields must be fixed here, as in #579. No shifted attachment, live
row, selected tag, selector, decoder or posterior hypothesis occurs.

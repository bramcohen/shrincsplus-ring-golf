# Aligning the physical fields of two Reader receipts

This isolates the first comparisons of ReaderReceiptBytes2752 (PR
#676). The two At facts can have different sources s and t. Each
source keeps its own Reached, Fits, fixed and chain-packet proofs.

## Exact projection premises

Use two receipts l,r at the same q, with

    al : l.At s w m q z
    ar : r.At t v n q y

The shared packet fields require s.pair = t.pair. The low saved
words need U s.seed s.hash = U t.seed t.hash. The upper fields need

    s.raw = t.raw
    mixed s.raw s.hash = mixed t.raw t.hash
    ∀ q, DirectGate.Direct q → t.hash q = s.hash q
    ∀ q i, cls q = some i → t.hash q = s.hash q.

These are separate projections. In particular, equality of
mixed does not determine the answers at the Direct queries.
In an installed tag specialization the last two implications use
the respective query class and ordinary agreement away from the
message coordinate. The U equality is a separate application of
labels_eq at the shared seed.

## Proof and Lean factoring

Generalize Receipt.At.shared to distinct source indices. The
salt and word still follow from the common key. Subtype.ext on the
digest word identifies the accepted payload, and thus place and
profile. Replace the old a.roots.trans b.roots.symm with
al.roots.trans (pair.trans ar.roots.symm) and derive across as
before. Recover Receipt.At.shared by reflexivity.

Generalize Receipt.At.lowWords to take the displayed U equality.
Apply al.allLabels and ar.allLabels separately to the two
Count.lowSaved equalities, then rewrite the resulting U, place
and accepted fields on the left. Project lo, mid and high from the
equality. The original theorem has the reflexive U equality.

Generalize Receipt.At.commonTop to take the mixed equality and
one chain-packet equation per source. Each TopReplay.trueLeaf
computes the same referenced layerLeaves from its own trial. The
mixed equality makes those reference evaluations identical. The
same-source theorem again follows by reflexivity.

Extract the physical body of Receipt.At.upperAndCarry into
Receipt.Shared.upperFields. It accepts the common top-leaf result,
DirectReads on both receipts at a common H, CoeffAt for both at a
common raw, and Scheduled for both at that raw and H, plus both
Calls results. The top pass comparison only uses commonTop and
DirectReads. Reuse topFields to identify the launch target and
Search.commonWon for ht2, ht1 and ht0 in order. The carry input to
each of the latter two layers is the projection of the previous
layer's result. Keep the original upperAndCarry as the same-source
application of this body.

For the cross-source application, use al.directReads directly
and compose ar.directReads with the Direct equality to express
both at s.hash. Obtain both setupBuilder results independently.
The right coefficient fact uses s.raw by raw equality. For the
right Scheduled fact its query list over mixed s.raw s.hash is
the list over mixed t.raw t.hash by the mixed equality. Apply
its Scheduled result and compose the answer with the classified
equality to s.hash. With commonTopAcross this supplies every
argument of upperFields.

The result compares the retained bytes through these installed
field calculations. Alignment of the owner snapshots and the
remaining selected reads is a subsequent step.

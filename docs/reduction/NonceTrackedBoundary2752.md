# Tracked boundaries (R.5.4.3.3.7)

Follow the mixed induction on B of NonceAcrossBudget and
NonceMixedLaunch. Use a new boundary relation with the same two
constructors as BoundaryFor. Promote the implicit live set in each
constructor to an index C : Finset (Slot h). This avoids reconstructing
C from a memory state. The smaller-call hypothesis quantifies over
every C and smaller budget. The charged quantity (B plus the remaining
offer and credit terms on each side) does not change.

## Invariant

TrackBudget C x g a b s t L R retains both good paths, both endpoint
bits and all the inequalities of AcrossBudget. In its success branch
only, with left endpoint u and right endpoint v, add

    (∀ z ∈ C, Hot u z) ∧ GoodAt x.p g (Hot (d := h) u) t v j

where j is exactly the right path length. There is no successful
observation to validate at a zero exit.

For a segment from (s,t,C) to (s',t',D) carry C ⊆ D, the left good
path and the right GoodAt at membership in D. On failure concatenate
using forget. On success first pull the live inclusion through the
terminal hot fact, then lift the segment's right path to terminal
Hot with mono and concatenate with the tail. This gives both the
unweighted prepend rule and its credit version since the stable
words preserve both credits and the left count. Weakening changes
only inequalities. A public walk is an OwnerWalkFor with an additional
right witness at any slot predicate with the same length bound.
Such a walk uses D = C. It need not have equal left and right lengths.

## Constructors

For ordinary transitions use the same Steps as OwnerWalkFor.ordinary
and keep the empty trace from drySteps. This includes static descent,
full-miss jumps, fresh and pending scans, head write and commit,
root entry, scan, empty update, move to offer, and reload. For child
and deep matches retain the listed singleton request on the right.
Rewrite its address by the matching operand equality, then use
publicJoin with the left header and position. In neither case is
a chain slot needed.

A tip is the only transition that changes the set. Use tipTracked
and its inclusion and tracked right path. The new fresh boundary
has precisely the resulting set. Keep all the original rank bounds.
At a selected offer, Evidence.pairedBook gives Paired C at the two
stations. Ready.listedTotal and GoodAt.offerHit supply both extra
fields. For a resumed offer use the public singleton at the unchanged
set. The callback credit bound and the bucket suffix induction remain
the original ones. A rejected insertion or full miss yields the
failure branch directly.

At the initial boundary use the empty set from mixedStart. Align the
physical return with the paid positive exit by exitUnique, ruling out
the failure alternative. The right GoodAt now uses Hot at the actual
physical return. The control argument of mixedReached, first positive
exit and GoodAt.observed give NormalizedOffer as in
NonceOfferObservation2752. This proof does not assert that a bare
permission implies tracking.

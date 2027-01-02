# R.12 — exclusion of every earlier picked place

Paper for f490388a8905af3ce8f8badea8637b0502dc5871. Names and indices
measured by inspecting the named modules. All equalities and
inclusions below are exact. Use the joint start of #679, the
coordinates of #680 and the installed draw of #678 with the shared
catalog of #677. Keep its ordered cache and recorded menu, even
though the accepted predicate is now the one from the failure fields.

## Work at the installed trial

In the proof of NoncePrefixIssued, retain z, ok, ω, t, w, s, reach
and Match. Write r,h,S for the raw, ordinary hash and seed at t,
and Y for the canonical table. Given an earlier picked place p
as in #678 we have

    hit : pick (mark s.pair) a = some p
    blocked : Blocked w m s.pair p.

These follow from the pick and Earlier at this index. Hence p is
in Before. The active PrefixMask of #677 yields off : ¬ s.menu.active p.
It applies here since changing accepted and the catalog does not
change this source. This argument does not assume the desired
PrefixMask for the new accepted predicate.

Take top from reach.fit and use ReplayVisits.makeShot top hit m
to obtain A and trial : FirstTrial A w.sk m w.h s.pair a p.
Then ¬ HasOffer A. Indeed shot_iff trial.place would give a Shot
and normalizedShot trial top hit A.r would make visit successful
on w.h at p. This contradicts notBlocked hit with blocked.

By Reached.firstBackground using directFixed and the undo packet
equality, A has RingBackground r h. Apply physicalLaunchGoal A
trial.bank and use the returned steps to get arrival from A.t as
in tracedPaidSplit. Apply Payment.chain. On Zero we are done by
#682 and the four-test formula of #678. On RingCut we have the
correct final carry by #682. Rewrite p by trial.place throughout
as necessary. Use b = focusedEntry at this carry. From #679 take
LocalSeek at (Payment.result A .ht0).2.2 and High. It remains to
exclude the positive owner exit.

## The full vector at an inactive place

Let Z = ordinaryZeros S h p. For G use the actual hash in
paidBase.ownerExitOne, namely Owner.extend of the E-focused
restriction of Y to the leaf at p. We claim

    vectorAt p (physicalZeros A.sk A.h p) A.h
      = vectorAt p (Ordered.canonical p) G.

First rewrite trial.key and trial.hash and apply firstVector from
NonceReachedTransfer. This leaves the physical vector on w.sk,w.h.
Use attachedExpanded and lastKeeps for this very installed trial,
as in orderedInactive in NonceOrderedData. The compiled menu has
the same off predicate. Its RecordsLeaf witness is

    fun a pos low => Or.inr ⟨p,off,a,pos,low,rfl⟩.

Apply inactiveVector with these witnesses and hb. The result is
vectorAt p Z h. This is the reason to keep the installed trial
parameters in the proof instead of quantifying over arbitrary
choices of the menu in a fit witness.

To finish, repeat focusedVector in NonceFocusedInput with G in
place of Ordered.focused. For every ring r' at the packed position
of p whose row is zero or whose degree is below seven, ringRowAt
gives the leaf row, and ring_inj excludes a quarter at this query.
Thus E holds and G agrees with h there by the on-row and extension
argument of #679. The extra permutation fixes ring packets by
#680. This is exactly LeafStable, so leafLabels gives equality
of the label functions. At each canonical tuple query, E holds by
its second branch. Use ringRowAt, phiShift_at_zero and the equality
deepZeros = Z from #679. This gives the tuple argument pointwise.
Unfolding vectorAt proves the claim. Also for every Ordered.publicAt
query G agrees with h by #679–680, and h agrees with A.h by the
Direct field of RingBackground.

## Use the zero trace itself

From the launch and RingCut.facts take firstSeeksWithRows and
then Front.receipts, exactly as in NonceObservedOffer.observedOffer.
In its selected branch the same witnesses as there construct
HasOffer A, already impossible. In its retry branch substitute
the returned stage index and apply Front.mixedZero directly with
g = G. Its premises are the front, launch, ordinary rows, physical
prefix and retry cut from this branch, LocalSeek and High above,
the displayed vector equality and the public agreement. Thus

    ¬ Owner.first Ordered.zeroExit G b.

The exit predicate agrees by reduction with the one in paidBase.
The place comparison in Uo₀ is reflexive. Consequently the owner
W holds, excluding p. There was no need to extract Checked,
Covered or any read set from a failing synthetic execution.

Together with #682 for the winner this proves both local tests
of #678 on the proposed draw. Use them in prefixOpening and the
shared pack equation of #677 in the proof of IssuedEvidence.
This is a mathematical argument conditional on installing the
specified constructions. Lean integration and the other visible
history obligations remain open.

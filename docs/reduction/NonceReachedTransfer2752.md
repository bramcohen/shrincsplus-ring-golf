# Reached replay from ordinary active observations (R.13.4.3)

For any ReturnChoice.Source s with Bank.book ⊆ D, DirectGate.Fixed s.menu
and s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb,
ReachedObservation.replay : s.ReachedObservation D → s.ReachedReplay D.

1. For any sk,m,h,a,p set g = firstHash sk m h a. Then
   vectorAt p (physicalZeros sk g p) g = vectorAt p (physicalZeros sk h p) h.
   Every deepQuery and ringQuery has low byte 231, so lowAway and
   firstHash_off imply equality there. In particular sampled agrees on
   seeds. Apply seed_congr followed by labels_eq to the dependency
   recursion, whose nonseed packets are deepQuery too. Hence physicalZeros
   agree pointwise. Rewrite both ring response functions in vectorAt by
   extensionality, including the packets built from these zeros.
   Public requests agree separately by Direct (low byte 0 or 4).

2. Let left and right reach (w,m,y) and (v,n,z). From right.producePaid
   take a traced paid receipt r, with position pos. By Receipt.callsOf and
   pos.active, the assumed observation supplies ActiveObservation for
   r.x.p with target (result r.x .ht0).2.2. Take a FirstTrial u of w,m at
   r.x.a and v.place n z by makeShot using left's root and picks pos.
   By left.firstRing obtain eligibility for u and equality of target.
   Rewrite place and target in the active observation to u's. In particular
   we keep the very same start, high proof, ordinary snapshot and examined
   ranks. Apply Ordered.activeObserved with the attachment and Keeps of
   left, using True for the new upper proposition. This gives a positive
   observation for w.sk,w.h. Use step 1 and u's key and hash equations in
   observedOffer, with launch and cut from eligibility. Thus HasOffer u.

3. By shot_iff and normalizedShot this is a winning visit of w,m at
   r's salt and digest. For an arbitrary receipt l at the right output,
   both picks give v.place n z, so changeInput transfers to l's inputs.
   This last step avoids assuming arbitrary receipts have paid traces.
   This proves ReachedReplay and therefore the winner prefix condition.
   Instantiation needs the installed ordinary observation and fixed data.
   This argument does not assert global equality of receipt tables.

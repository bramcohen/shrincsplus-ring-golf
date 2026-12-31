# Live replay and the two endpoints for ShotTransfer

This is a conditional reduction of sections 2.4.1, 2.4.4 and 2.4.5.
Use the changed selector of ReaderPhysicalSupport with the predicate
in ReaderPhysicalEligible and W22 sources at 76e3ec6df. Keep the
direct record hypotheses and Bank.book inclusion of those notes.

## Recovering live labels for any fitted trial

Fix t, s = returnSource rows rules hb Q t, H = ordinaryHash t,
S = s.seed, L = ordinaryVector rows t. For a trial w and place p,

    s.Fits D w → s.menu.active p →
      ReplayLive L p w.sk w.h ∧
      ∀ m a, ReplayLive L p w.sk (firstHash w.sk m w.h a).

The seed equality needed to read L after scanInput and grantSource
is the projection check of ReaderPhysicalMigration. No installed
carrier or indexAt representation of w is required.

Open Fits to obtain a signing r and its gate with Attached at
d = r.menu s.menu H and Keeps for w.h. Fix yes : L.success p and
a rank present in its chosen snapshot. Use rankMembers with menu
**d** and g = H. To check its hypotheses, Signing.menu changes only
payload. Thus visits and active reduce through compiled and
SignedRow.menu to the values installed by Cache.install. The visits
field is L.reads.requests.cache.examined. Both active hypotheses
are the given activity. For the labels equation take the ring
answers of H and tuple at packets p (ordinaryZeros S H p). The
equation is the data projection of ordinaryVector, by definition.
For QuarterCoverage let the test be d.examined on those packets.
Given a quarter and membership, use the quarterExam disjunct in
examinedInput with witnesses p, the given activity, yes, the same
owner, sector, sector bound, rank and membership. The last equation
is reflexive. vectorSource changes recorded, scan changes keep and
fixed, compiled enlarges keep and fixed, and none removes this
disjunct. rankMembers now supplies ExaminedRank on the actual
attached menu, even if its other fields depend on signing. Apply
examinedVector with this attachment, Keeps and hb at each degree.
This proves the first conjunct.

For the second conjunct the entire installed vector is unchanged
by replacing the message query. Use localZeros with firstHash_off
on the first conjunct of permitted. For any ring r at p, ringRowAt
gives row some (.leaf p). The one changed index is a msg by
nonce_index as in ReaderPhysicalEligible, hence framed by frame_msg.
framedAway p contradicts that row. Apply reveal_other for every
such ring. Thus LeafStable holds and every entry of the quarter
tuple agrees by function extensionality. Expand vectorAt, then
rewrite leafLabels and the tuple as in vectorAway. This proves
the vector equality without postulating agreement on all Away
queries, which could include the changed message. Rewrite the
first conjunct by this equality.

## Which successful witness to use

Open ShotTransfer for that s at w,v,m,y,z and receipt l. Let
p = v.place m z. By the v-side kept hypothesis and Fits' second
field s.menu.active p holds. This is the activity needed even
for w. There is no inference that w.place m y = p. In
transfersOfShots the receipt supplies the pick by pos.picks.
The two top equations are projections of Fits. Apply makeShot
to each top equation with that pick and m. These are the two
FirstTrial records x and y' of the inner implication at p.

The hypotheses x.bank and y'.bank here mean the bank fields of
the respective FirstTrial proofs. Apply physicalLaunchGoal as in
paidSplit. Its steps give Arrived via .steps and .next rfl. Apply
launchSplit to each to obtain a failure or a physical return.
On the x side Shot.success already gives a returned payment
and hasOffer_iff excludes failure by the visit calculation of
paidSplit. On the y' side the split alone gives no success.
When the upper comparison supplies a cut, use ringSplit instead
for the last step. Both FirstTrial records qualify by the
firstHash argument of ReaderPhysicalEligible.

Crucially, the supplied Shot x need not be the selected reading.
Project success from cache activity and let B be the one chosen
reading. By OnSupport it has an eligible paid witness b, Shot b B,
and agrees with L.data p on its own present cells. On **every**
such cell the two normalized vectors agree with B, by the two
applications of fitted replay just proved. Nothing has been
asserted about agreement with the ordinary vector at other ranks
used by the supplied x. Use b as the successful physical reference
for comparison with y'. Its message, salt, secret and digest can
differ. This requires the upper comparison for eligible prefixes
across digests, including equality of the carry with b, and the
one-sided owner induction. A same-digest upper lemma for x,y'
alone would not suffice for this route.

## Conditional endpoint lemma

Take b's ReturnedOffer and use its own launch and cut to construct
f with firstSeeksWithRows as in ReaderPhysicalAcross. Take the
right launch and cut on y' with front g and model seek B'. Assume
the synchronized suffix theorem supplies the following modified
pairBudgetFor. Its left prefix runs from f's physical seek under
b.h and its right good suffix runs from B' under y'.h with
permission at .leaf p. The two alternatives are

* Typed at the right endpoint and right suffix length n satisfying
  n + 84845 ≤ CYCLE_LIMIT − 33688580, or
* RetryCut at the left endpoint on the owner layer.

No common capture or third execution is needed. In the second
case concatenate f.pre, the physical seek prefix, the supplied
left suffix and ownerCut. The other prefix from this exact
cut state uses the front of b's ReturnedOffer, its pre and post
and packed at its selected typed endpoint. sameOwnerEnd would
identify the two endpoints, contradicting log_not_issued as in
ReaderPhysicalAcross. In the first case concatenate g.jump,
g.permittedRun and the supplied good suffix. Its hash already
is y'.h. The total cost through packing is bounded by

    1 + 33688579 + n + 84845 ≤ CYCLE_LIMIT.

Apply ModelRun.won. In Stages.outcome rewrite the three true
upper flags from the right cut and then won. This contradicts
FailedAt in ringSplit, leaving HasOffer y'. Apply shot_iff at
the FirstTrial place equality to obtain the required right Shot.
This concludes ShotTransfer under the stated upper and suffix
hypotheses. The role of the one-sided induction is to use only
the projected cells seen by B while establishing those suffixes.
It remains a separate obligation.

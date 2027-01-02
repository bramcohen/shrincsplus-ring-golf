# R.12.2.2 — equal bytes across distinct sources at one issued key

Paper for f490388a8905af3ce8f8badea8637b0502dc5871. The fields,
layer order and index ranges are measured from the named Lean
definitions. The argument is exact and conditional on the installed
data layout of #667–668. It does not assume desk agreement.

## Statement

Take two live members t,u represented at the same refined tag as
in #667, with the pinned seed, common signing input and offerInputs
of #668. Use the winnerOrdered specialization of #672. Let s,s'
be their issuedSource values and let D contain Bank.book. Suppose

    s.Reached D w m z,    s'.Reached D v n y,
    issuedKey w m z = issuedKey v n y = q.

Then z = y. There is no equality assumption on the trial messages,
trial keys, full salts, member message tables or accepted sets.
In particular the two Reached facts may come from different catalog
lookups, each witnessed by a message other than the desk message.

Use issuedSource_unchangedBy as in #672 to work before installing
the catalog. Write d₀ for winnerData and F for offerInputs. Both
sources now use orderedData d₀ F. Use directFixed for each, and
each chainPacket equation by rfl as in NonceOwnerOrdered. Below
module names starting with Nonce abbreviate Uniform2752Nonce.

Write h,g for the ordinary hashes and raw for the common raw table.
The inputs from #668 used below are precisely

* equal seed and agreement of h,g outside the message image,
* equal signing pair by scanInput and the common normalized scan,
* equal orderedTable and ordinaryVector at each place.

These parts of #668 precede using the ticket sets. In particular
there is no appeal to the grant comparison that the byte theorem
will enable. Recall that the table equality uses offerCarryOf_congr
and eligiblePaid_iff_of_schedule. Equal seed alone would not give it.

## Align the receipts

Apply Reached.producePaid independently. Write l,r for the receipts,
al,ar for Receipt.At after rewriting the keys to q, and keep both
Traced, PaidKept and OrdinaryRows witnesses. Obtain Calls from
Receipt.callsOf on each trace.

Build same : l.Shared r by the proof of Receipt.At.shared in
NonceReturnFields. The one change is to compose al.roots, equality
of the signing pairs and ar.roots.symm. Salt and word follow from
the common q. The word fixes the accepted subtype by digest and
Subtype.ext, hence the place and profile. Rewrite Paid.across with
the common place and roots. Here the accepted subtype in the receipt
is distinct from the source predicate Wins.

For lowWords in NoncePaidCatalog apply allLabels once per source.
The intermediate U values agree by labels_eq at the common seed,
since every deep packet used in this comparison has byte 231.
Insert this equality in the proof comparing Count.lowSaved after
rewriting same.place and same.accepted. Project lo, mid and high
as there. This gives the saved comparisons at 1 and 4 through 47.

## Use a common reference for upper reads

The class test cls q = some i implies byte 0 or 4, as does Direct q.
Hence mixed raw h = mixed raw g by unfolding UpperWalk.mix. From
al.directReads and ar.directReads get both DirectReads at **h** by
composing the right result with g q = h q on Direct queries.

Run setupBuilder independently on each receipt. Keep both CoeffAt
results. Convert the right Scheduled raw g r.x.h to
Scheduled raw h r.x.h by rewriting the mixed hash in the query list
and composing the result with g q = h q at its supplied cls proof.
This is exactly the definition in NonceBuilderSchedule. It requires
no equality at a message cell.

For commonTop in NonceSelectedTop use TopReplay.trueLeaf twice,
with each source's own attachment, Keeps, coefficient and packet
proof. The two resulting evaluations of layerLeaves 0 3 0 coincide
by the mixed hash equality. This gives the common evaluation of
Top.leaves needed by same.topMarks on the two PaidKept receipts.

Now repeat Receipt.At.upperAndCarry in NoncePaidCatalog starting
with these commonTop, DirectReads, CoeffAt and Scheduled results.
TopReplay.passRead gives the common full pass, topFields gives
nonce, label and top path, and the label identifies the launch
target. Search.commonWon now takes raw and h for both sides. Its
SearchPublic comparison uses the Direct projection as in that
proof. Apply first at ht2 with equal input by reduction, then at
ht1 and ht0 with the second projection of the preceding result.
Keep the joint Won witnesses at all layers.

In NonceBuilderSelected use readBuilder separately at each source.
The two reference values coincide after same.builderTree and
same.place because reference uses its hash only through mixed
(NonceBuilderAcross). This gives SameMark for every index used in
selectedMarks. Apply SelectedMarks.upper with the topMarks above
and SelectedMarks.bank, giving the two parts of allSelected.

## Align owner cells using each source's own start

Use the two specializations of reachedStart_offer from #672,
at t and u respectively. Apply each to its own Reached, At,
Calls, PaidKept and At.active. This yields LocalSeek and High at
each member's own start. Do not unpack an abstract ActiveObservation
and then identify its existential snapshot by fiat.

Put p = l.x.p and transport r.x.p to p by same.place. As in
orderedObservation, At.active gives orderedCache.active, whose
first projection witnesses orderedTable p = some e. Use the left
witness e and transport that equation to the right by equality
of orderedTable at p. Apply orderedExamined on **each** side with
its own active proof and its equation for e. Apply Receipt.At.focused
(NonceOwnerFocused) separately with the corresponding LocalSeek,
High, table equation and examined proof. This gives two AlignedOffer
proofs at e. Their label arguments agree by equality of ordinaryVector
at p, since these arguments are precisely Count.vectorAt evaluated
at ordinaryZeros and the ordinary hash. Thus same.alignedCells
in NonceOwnerAligned gives l.PaidCells r. The invocation on the
right uses same.place.symm for its place argument.

## Assemble and apply

Use the last lines of paidComparisons from NoncePaidCatalog:
form MatchedChoices from the owner equality and joint Won witnesses.
Use lowWords, left, right, bank, ring, top, topPath, ownerPath,
matched and the selected words for RemainingCells. Apply
same.callbacks with both DirectReads at h, matched.pairs and the
selected words. Then same.compareRemaining supplies Comparisons,
including the remaining saved ranges 69–90, 91–111 and 112–133.
Use Comparisons.fields and same.sameBytes with al.bytes and
ar.bytes. This proves z = y.

For each ordered pair of matching visible sign occurrences at desk
message M it now suffices to prove the following single transport.
If the first **installed** opening is some q and the first source
has any Reached witness at q, the second installed opening is
some q and the second source has some Reached witness at q.
By #672 and the result above this gives equal replies, including
absence by the reverse implication. Moreover q.1 is the wire salt
of the output by issuedKey. The definition of Signing.digest and
opening gives q.2 equal to the ordinary hash at msg q.1 M, converted
to Fin, on both sides. Thus the very same ticket is added at the
same place by ReaderInstalledGrant2752.tickets. This last step
uses M, not the possibly different Reached witness message.
Induct over the successful annotated entries as in #668 to obtain
the grant comparison without its posterior-prefix premise.

This transport of presence at a common installed key remains a gap.
It is a sufficient condition. Equal posterior lookups alone have
not been shown to imply it. The byte theorem compares two existing
receipts and does not create the second one.

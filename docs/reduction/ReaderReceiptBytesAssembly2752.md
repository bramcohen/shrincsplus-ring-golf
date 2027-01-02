# Assemble the same bytes from two reached Reader receipts

This completes the conditional byte argument of PR #676 using
ReaderReceiptAlignment2752. In the installed specialization use

    F₀ = offerInputs input f
    d₀ = orderedData d F₀
    s(t) = issuedSource d₀ hb Q t.

For each equal-tag pair t,u suppose the following comparisons hold.

- The source pair, raw table, and U labels agree.
- The ordinary hash agrees on Direct queries and on queries with a
  present chain classification.
- orderedTable d F₀ and ordinaryVector d.row agree at t and u.

Then SharedKeyBytes input d f hb Q tag. Each hypothesis is about
the original source descriptors. The source of the new shared
draw is the same by shared_source. No equality of its signing
replies is used.

## Three pieces of the proof

For the lower selected marks, generalize Receipt.At.selectedMarks
to two sources using mixed s.raw s.hash = mixed t.raw t.hash and
separate packet proofs. Obtain each MarkRead using its own readBuilder.
The reference terms then agree by same.builderTree, same.place,
and unfolding BuilderReplay.reference, which depends on the source
only through mixed. Keep the same-source entry point by reflexivity.
For the full selected bundle, apply SelectedMarks.upper to the
common top leaf comparison and SelectedMarks.bank directly.

For the owner cells, apply reachedStart_offer to each receipt
with its own source, Reached, calls, PaidKept and active proof.
This supplies each LocalSeek and High. The left active proof
selects an entry e of orderedTable at p := l.x.p. The same table
e is present on the right by table equality. Use same.place to
transport the right start to p. Apply orderedExamined on each
side with its own activity and its own equation for e, then
Receipt.At.focused with its own LocalSeek and High. Rewrite the
right label argument at p by ordinaryVector equality. Invoke
same.alignedCells on the resulting two AlignedOffer proofs.

For the assembly, take the two Reached facts at equal issued keys.
Apply producePaid separately, transport the right At to the left
key and use sharedAcross to get same. In both sources directFixed
and the packet identity follow from orderedData and the installed
row constructors. The mixed equality follows by a pointwise split
on cls after unfolding mixed and mix. In the none case the common
raw table gives the answer. In the some case apply the classified
agreement. Now combine upperAndCarryAcross, lowWordsAcross, the
selected bundle and owner cells exactly as in paidComparisons.
Both DirectReads use the left ordinary hash as reference, composing
the right one with the Direct agreement. Use the owner query and
joint upper hits for MatchedChoices; same.callbacks gives the
remaining callback equations. Apply same.compareRemaining and
Comparisons.fields, then same.sameBytes with the two At.bytes
witnesses. This returns equality of the reached signatures.

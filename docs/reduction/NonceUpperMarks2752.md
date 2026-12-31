# Common saved upper marks at slots 69 through 133

At 0273e681c. Use the two traced receipts from NonceLowerReceipt2752
and the eligible hypotheses of NonceUpperAcross2752 at the same
place, with the same raw array and ordinary table. Strengthen the
producer to keep PaidKept as below. In the opens of ReaderFieldsJoint2752
the intermediate goal is

~~~lean
def TwinAnswer (l : Layer) (v z : MachineState) : Prop :=
  ∃ u c a, Completed (parent l) u v a ∧ Back (parent l) v 1 ∧
    Completed (parent l) c z a ∧ Back (parent l) z 1

theorem pairedDigits {l : Layer} {v z : MachineState} (h : TwinAnswer l v z) :
    ∀ i, i < Attached.count l → Reveal.digit v i = Reveal.digit z i
~~~

Eliminate the witnesses and apply Attached.same_digit. The saved
slot conclusion is equality of PackValue.triple at both receipt v
states for every i in [69,134). Use the following construction.

## Keep a common answer on the final successful turn

Strengthen the universal continuation of Together in
SignLogLowerReturnLoop2752. At the returned peer state z conjoin
to FinishRun the implication that a some tag gives TwinAnswer at
the original result and z. Failure with none is vacuous. In the
done branch with a heap, expand peer to keep the proof in pairedTurn
before it is projected. Its zero and resume alternatives contradict
the turn equation by the same register computations as in pairedTurn.
In the remaining case keep d,e,back,back'. Their answers agree by
applying the left hash to qu from rootPair, namely query_congr on
both jump states composed through query_eq. In the more case pass
on the recursive conjunction unchanged, since the two final states
are unchanged by append. The termination argument is unchanged.

Use the strengthened continuation on the other physical seek in
NonceLowerCallback2752. The right suffix replay changes no state.
TwinAnswer only mentions the common answer, so survives this step
without any change of the hash in Completed. Substitute both actual
callback equalities from hit_unique. Do this for each layer. The
result supplies the first four conjuncts inside callbackPairAt.

## Keep the top bank throughout dispatch

In the strengthened bankWinner use ScanKept, projecting ScanB by
ScanKept.scan where needed. For initialization keep the BankFrom at
the first scan as in BootProof.Returned.initialKept, using keptBoot
and first_mem on the same returned boot. For dispatch_banked use
KeptSteps.direct_exact and marked_exact on the live alternatives,
as in edgeKept. Both alternatives receive the same f or adv of
the existing dispatch. The inactive alternative uses the unchanged
guard PC. On payment keep PaidKept.ofScan at the chosen x.

For the failed branch of launchSplit retain BankFrom x.old instead
of only its small field. At a lower zero use record.top. At the
owner zero use f.topBank.move kept. Extend the incoming BankFrom
from x.tree to x.old by transitivity of Kept, retaining the new
small field. In Back.zero_banked the caller_zero mem equation gives
Kept by of_frame. In failure_banked the displayed banks gives
BankFrame.kept, so apply BankFrom.extend and ScanKept.reenter.
The Cut with the new scan predicate therefore has the same live
and terminal alternatives, and live_cut feeds the next induction
step. The winner now returns PaidKept on success.

## HT2 reads the top bank

At each launch take Launch.topRun. At its HT2 callback the word
at 0x1100 has natural value x.p.2.2.2.val by the pos proof of
TopRun.field. Hence the words agree. For i < 22 set
k = Reveal.Top.width i − 1 − digit.toNat using the left callback.
Both widths are positive, so k is below the width even before
using the digit bound. By cases i = 0 the two widths are 42 or
43 and the index in TopRun.marks is exactly Reveal.Top.mark at
the common leaf and left digit. Use PaidKept and the actual head
in that lemma on both sides at this same k.

The values in the two Stored predicates agree. Indeed rewrite
idealLeaf backwards by HT3Coeff.leaf_eq using the bound 412,
then apply congruence of the three getD operations to the common
Top.leaves evaluation of NonceFullPass2752. This evaluation is
before the projection to endpoints. Each of the three components
of Stored now proves the respective low, low+8 and high equation
of selectedWords. This compares full words at the selected index.

## HT1 and HT0 read the preceding builder

For each preceding layer b in ht2, ht1 use head.bufferAt b on
each side and NonceBuilderInputs2752 for the two launches.
Set f = row x.p b. By selectedBound this is in range. Strengthen
the selected leaf case of NonceBuilder2752 to the following output
for each d < chains b and j ≤ rounds b, writing X(d,j) for the
reference live node just before turn j, with the endpoint at the
last index.

    MarkRead b (r.callback b) (slot b d j) X(d,j)

Specifically, extract the selected leaf by Builder.marks through
base.visit and LowerLeaf.All.selected. This gives difference zero
and preservation of the selected buffer on the remaining leaves.
The chain and round induction of NonceBuilder2752 computes every
X(d,j) starting at the common polynomial evaluation, including
the final endpoint. Strengthen the ViaMarks induction to keep the
reads for j from the current round up to but excluding rounds.
In the end case this interval is empty. In next at k use the
zero-flag save for the current live node at k, MarkRead.save,
and the remaining frame as in MarkLaw.suffix. At j > k take the
induction result with the next reference node. The reference is
fixed by the forward computation even if two earlier nodes could
give the same endpoint. At rounds use effect.value rfl in
MarkLaw.body. Keep earlier slots by effect.frame and all slots
by out.bank. Use the frames in SavedRuns.after, MarkLaw.leaf,
Builder.marks and SavedRuns.move through the final buffer supplied
by head.bufferAt. These steps use only MarkRead.move on the stored
word triple, so the specific reference node is preserved.

Now apply head.carry with the front and Held of this receipt.
As in KeptHead.fieldEq, mark_nat and slot_lt justify each offset
in the buffer. Thus the same MarkRead holds at r.revealAt b,
respectively the HT1 and HT0 callbacks. For index i below the
revealing count, d = i is below chains b and
j = rounds b − (digit left i).toNat is at most rounds b.
By cases on the two layers, width b is rounds b + 1 and the
address markAddr b (slot b i j) is Reveal.Lower.source .two
or .one at that left callback. Apply FoldRound.Represents.parts
to both MarkRead proofs at the same i,j. Transitivity on the
three limbs gives threeWords, completing selectedWords.

## Project the saved slots

Combine selectedWords and TwinAnswer into callbackPairAt for the
first states of the retained priors. At each index use selected_record
and the two KeptHead.fixedMark fields directly. Use the three
intervals of upper_pair, starting at 69, 91 and 112 respectively.
This avoids choosing another prior from Front.callbackTrail.
No assertion about the earlier owner slots follows from this proof.

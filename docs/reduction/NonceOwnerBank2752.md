# Owner observations at a common return

This supplies 5.7.4.6 conditional on the physical lemmas of
ReaderPhysicalAssembly at a8a7db619 and the selected builder
calculation of [NonceUpperMarks2752](NonceUpperMarks2752.md).
Use HeadAgreement from Uniform2752NonceReturnBytes at the changed
returnSource. Keep the two Receipt.At, Shared, Fits and kept proofs.
Retain the physical hypotheses of Assembly at this one member.
The owner comparison here needs only the existing receipt fields.

## Lift replay to the two actual supports

Let p be the common place and L the ordinary vector. Write A(x)
for vectorAt at x.sk, x.h and their physical zeros at p. For each
of the two receipts take x = l.x in turn. We claim there is a
reading R such that

    Shot x R ∧ SameControl B R ∧
      ∀ o t i, R.2.2.present o t i → ∀ k, A(x) o t k i = L p o t k i

where B is the active selector reading fixed once at p. Moreover
we can retain l.offer itself as the ReturnedOffer in R's hit.run.
This last fact matters when using a prefix starting at a particular
cut. To prove it, inline snapshotOfReturned on l.offer, as in
shot_iff. Keep the CallbackAt constructor with its explicit receipt
and Reached fields alongside the snapshot. Substitute x.p = p
before making the Reading. The key and hash fields are reflexive.

Activity follows from kept, place and Fits. Eligibility of x follows
by the fitted trial projections for its actual hash. ReplayLive from
ReaderPhysicalFitted applies at the actual hash by At.sk and At.hash.
At this point it gives the equation only on B's support.

Use Assembly's one-reference comparison with B on the left, X = x
on the right and suffix x.h. Use x's actual model front. Prepend
its jump and permittedRun as in ReturnedOffer.pairedHit. This gives
a Typed endpoint j reached from modelEntry x under x.h with B.Returns j.
Independently R.ForPaid.peer gives R.Returns j' and ModelRun x j'.
The model entries agree by definition even if different fronts
witnessed the two existentials. typedUnique on the two prefixes
gives j = j'. Apply Vectors.controlOfReturn to B and R with their
Realized proofs. The first projection of SameControl transports
present back to B, proving the claim by ReplayLive.

## A common right endpoint

Fix X to be the first receipt's paid record. Fix one right model
seek b from X and suffix X.h. Use the one-reference proof again,
now once from each actual R, with that receipt's own returned cut.
Each actual support agrees with L by the claim. On each such
support A(X) agrees with L too, by SameControl with B and replay
for X. This supplies exactly the support equation of Traversal.
The common deep, public and carry hypotheses are those of Assembly,
using eligibility of both actual records. As in its Controls proof,
the carry is independent of the choice of cut for X.

Keep the success witnesses of ReaderPhysicalPeer before projecting
Returns. In each comparison write s,t for the physical and model
pre-callback states, i,j for their typed endpoints. The left i
equals l.i by typedUnique from the same returned cut, using the
prefix of l.offer and its Typed witness as in ReturnedOffer.pairedHit.
The two right j agree by typedUnique from b under X.h. In each
comparison retain Roots, OwnerView, Book, the two Done proofs and
the equality of offer queries and answers from ReaderPhysicalPublic.
This construction never needs an equality of ordinary vectors at
unvisited ranks. B may have a different digest from both receipts.

## The six query operands survive

Use the following local lemma with the opens of SignLogA5OfferPair
and LogCap.OwnerPass.offerFrame.

~~~lean
theorem query_after {s i : MachineState}
    (pair : Pair (regs s)) (snap : regs i = regs s)
    (fr : offerFrame s i) : query i = query s
~~~

Prove equality of words by function extensionality. For 0 and 1
apply fr at 4328 and 4320. Both are below 0x4000, outside the owner
save area and different from 0x18f8 and 0x2008. For 2 through 5
rewrite x17 and x18 by the left and right projections of snap.
Entry bounds put the pointer and pointer plus eight in
[0x104000,0x800000), with no wrap by BitVec.toNat_add_of_lt.
These addresses satisfy Outside, both disjunctions of Away and both
disequalities, so fr applies. All remaining words are zero. Rewrite
the words function in query.

For the actual v = l.v take Roots and chosen.done from AtSelection
in l.offer. The two Occupied.entry proofs using inv.left give Pair.
For s and t use the mixed Roots in the same way, rewriting by its
left and right register equalities for the right Pair. In each case
use Done.snapshot and Done.frame. Thus

    query v = query l.i = query s = query t = query j.

The middle equality is the mixed offer equality. In particular
the two actual queries agree. More precisely each l.x.h (query v)
is X.h (query j) by the mixed public answer equation. The mixed
right Done may have been rewritten with the left answer. Retain
the answer equation before that rewrite. No inversion of a hash
or reconstruction of a pre-callback state is used.

## The 21 bank records

The conclusion is ∀ j : Fin 21, l.r.reads.bank j = r.r.reads.bank j.
Use the common answer a just proved. In the selected builder
calculation of NonceUpperMarks take b = ht0. Its induction is
uniform in b through MarkRead, before the case distinction identifying
the upper sources. Use head.bufferAt at ht0 and the common selected
row and polynomial inputs from NonceBuilderInputs. Here chains = 21,
width = 54 and rounds = 53. For each j take d = j.val and
k = 53 − decoded a j in natural numbers. Then k ≤ 53, including
the endpoint k = 53 supplied by the final save. The two MarkRead
proofs have the very same X(d,k).

Use KeptHead.carry with each receipt's own front and held at ht0.
The revealAt state is v. Move the three reads using mark_nat and
slot_lt as in KeptHead.fieldEq. Unfold markAddr and slot to obtain
exactly winningMark a j at 0x800000 + 24*(54*d+k). Apply
FoldRound.Represents.parts on each side and compose at displacements
0, 8 and 16. OwnerCodec.tip changes only a register. Expanding
lowerValue, bytes, collect and Retained.reads now proves the result.
This leaves the menu captures and owner path to separate comparisons.

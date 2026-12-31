# Keeping the actual searches in a receipt

Use ad8c6bb49 and the comparison in
[NonceLowerCallback2752](NonceLowerCallback2752.md) at 470697a8f.
This is a producer refinement. In R9aPaymentSplit2752 the outer
ReturnedOffer and its inner AtSelection each existentially choose a
front. Eliminating them separately does not identify the two fronts.
Nor can one recover an arbitrary stage's first state from the
existence of another stage in HandedAt.physical.

## Interface

Use the opens of Uniform2752NonceReturnReceipt in ReturnChoice.Source
and additionally open A5, A5.Payment and Signer.Scan from their
original namespaces. Use the following extra predicate on receipts.

~~~lean
def Traced (l : Receipt) : Prop :=
  ∀ k : Attached.Layer, ∃ u s,
    Search l.x l.d l.mid k (input l.x k) u s
      (l.r.pr.first (Attached.lower k)) ∧
    (l.r.pr.first (Attached.lower k)).getReg .x10 = 1

theorem tracedOf {V : Type} {D : Finset Query} {s : Source V}
    {w : Trial Empty} {m : Message} {z : Signature size}
    (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l
~~~

Only these three existential searches are required. The Picked
fields for the exact pairs on l.r.pr are already in l.head.stages.
In particular no new global uniqueness of ArchiveAt is needed.

## Construct the three stages before hiding witnesses

In the success branch of Payment.Search.pass keep the local stage
used to construct handedStep. More precisely, strengthen the
postcondition passed to Issue.Pass by replacing the existential
stage inside handedStep with the same existential with one extra
conjunct stage.first = t, where t is this Search's result. Retain
the original HandedAt by projection too. This conjunction holds
by rfl for the displayed stage in R9aPaymentHandoff2752. The
predicate passed to Pass may depend on t, since the search is fixed
before pass is invoked. Use the same Pass.transfer in the three
cases of Search.carry. Keep the strengthened existential unpacked
at the caller. The other two clauses of Pass use no new facts.

Run Payment.chain with the following explicit choices.

* At ht2 take s = w and the Entry of the ht2 clause of
  entryOfIncoming. Use lowerReturns with that Entry exactly as
  in Payment.search. On success retain the search, one, and the
  strengthened step with stage a2 ending at z2.
* At ht1 use s = z2. Construct Entry by the ht1 clause with the
  previous concrete step, forgetting the extra conjunct. Its
  incoming state is the preceding treeRun endpoint. Its y is
  input x .ht1 by definition of result. The pre length is 567.
  Invoke lowerReturns and carry as before to get a1 ending at z1.
* At ht0 use s = z1 and the ht0 clause with both concrete steps.
  Here y is input x .ht0 and the pre length is 346. Keep a0
  ending at z0, the ring entry. The final treeRun endpoint is u.
  Each search with a false flag still gives exactly the Zero
  branch of chain by Search.compare and flag. The ordinary
  HandedAt projections give Chain.mid, Chain.low and RingCut.

At each success use Search.tag.mp on that layer's flag. Thus all
three stage first states come with the two facts in Traced.
Do not subsequently extract a new stage from the erased step.
Keep for each a the rest of its handedStep data, including the
StageReturn, Picked, Handed, bounds and LowerSiblings about a.

## Keep the initial pair in the owner induction

At fixed x, a, b use this predicate in A5 in place of AtSelection x.

~~~lean
def AtPair (x : Paid) (a b v t : MachineState) : Prop :=
  ∃ right h c, Held a b v right ∧ Roots h c v right ∧
    OfferReads x v ∧ ChosenOffer x v t
~~~

In ringSplit use firstSeeksWithRows on the ordinary final ready
proof and retain its f : Front x d w y u z a b. The two initial
seek states a,b remain fixed for the whole following induction.
For specificity, parameterize Live.Receipts in R9aPaymentBound2752
by a,b before the current s,t and use AtPair x a b as the
receiptBudget predicate. SmallerReceipts already binds a,b.
The predicate in mono, prepend and the pure budget inequalities
is unchanged from premise to conclusion. In the search induction
pass a,b as the endpoints on the **left of Held**, including in
SmallerReceipts. Held.move changes only the right endpoints.
Thus the strict rank and slot inequalities apply verbatim. For the
bucket and index continuations in R9aPaymentBuckets and Index the
arguments i,j of receiptBudget change while a,b do not. In the
success branch of Front.offerPairReceipt in R9aPaymentSelect take

    ⟨t,h,c,k,p,v,⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩⟩

from the existing constructor, dropping only the existential
prefix through ready. The typed right result and resume branch are
unchanged. This is the only introduction of the successful payload.
The failure branch of receiptBudget has no occurrence of its
predicate. Consequently Live.pairedReceipts and Front.receipts
return the same sums and prefix split with AtPair x a b. With f,
launch and ready this also introduces AtSelection x by the original
constructor, hence the ordinary ReturnedOffer at the same v,t.

## Assemble the retained prior with those stages

The concrete last step gives Prefix from u to z0 of length 359
under ownerStop. Compare with f.pre at residual zero to get
z0 = z. Substitute before constructing the prior. In Front.headPrior
take the displayed prior with call2 = w, call1 = z2, call0 = z1,
ring = z and stages a2,a1,a0. Each field of its proof comes from
the kept stage data exactly as in SignLogRetainedHead2752. In
particular the Mark, nonce and label bounds used by HeadTrail
belong to these very stages. Repeat Front.keptHead with this
specific prior and the AtPair data at the same f. All three
applications of Prior.move change only tail by SignPathStages.
Thus after each move, projecting first at each of the three layers
still gives the chosen callback by reduction. This proves Traced
for the resulting retained record, after substitution of the three
stage.first equalities.

In ringSplit return this record, its KeptHead, front, launch, Held
and the three search facts alongside the original ReturnedOffer.
Thread the bundle through launchSplit and paidSplit on success.
In BankHistory.bankWinner use that strengthened paidSplit at every
dispatch. On skip or failed payment recur with exactly the existing
Past proof. On success use the original offer for from_offer and
carry its extra bundle alongside the last offer field of Winner.
The same strengthens issuedWinner and winnerOf. Now in receiptOf
take this bundle instead of invoking ReturnedOffer.keptHead anew.
The buffer equality still uses the original offer.arrived and
the same endpoints. Roots, key and salt arguments are unchanged.
This constructs tracedOf.

## Consumer

Insert Traced l and Traced r after the two At hypotheses in
HeadAgreement. In bytesOfHeads use tracedOf twice and pass the
two extra projections before common. This suffices for the original
BytesAgree goal. At equal place, start the callback comparison at
ht2 with input zero, then use the preceding eligibleResult target
equality as input equality at ht1 and ht0. Use the searches supplied
by Traced on both sides and pickTwo, pickOne and pickZero for
picked_words. This settles the lower nonce, label and lowerNode
comparisons under the eligibility and public query hypotheses of
NonceUpperAcross. The owner reads have their own comparison.

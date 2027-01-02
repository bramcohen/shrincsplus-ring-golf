# Paid branch of IssuedAdvance2752 §1

Conditional pass at 0952cd00e (w23) with a correction to the
description of orderBudget.finish. I checked R9aPaymentSplit2752
at 608184ede and ReaderInstalledReceiptSelect, ReceiptSplit,
Catalog, R9aPaymentScan and ReaderWriterScan at 113930c70.

## The success predicate

PaidOrder x is an additional **success** conjunct. In
ReaderInstalledReceiptSplit2752.orderBudget.finish the positive
case appends win j seq rj beside sel. The negative case is
.inr retry, unchanged for all P and Q. With the ordered proof
take Q = PaidOrder x and change P to

```lean
fun v t => LinkedSelection x v t ∧ AtPair x a b v t
```

using AtPair of NonceLowerReceipt2752, a,b the original two
seek endpoints. In Front.linkedOfferPairReceipt use the chosen
left offer with done dn and hit hit. The right endpoint is t
in that local context. Use the tuple t,h,c,k,p,v and this
chosen offer. The same k appears in the logged witness. The
two callback frames and num,pads,lim give k.move on retry.
Its initial endpoints stay fixed. This change preserves the
arguments for f.typed and every numerical bound. In the shared
receipt alternative of ReaderMeasureBudget2752 use AtPair as
P directly and reconstruct the two projections at the outer
front. That alternative needs no PaidOrder.

In ringSplitForward retain f and logged from firstSeeksForward.
Reconstruct LoggedAt with the Held proof taken from this AtPair
and that outer logged, avoiding any identification of
existential endpoints in the old LinkedSelection. Reconstruct
AtSelection with the same launch, f, ready and AtPair tuple.
The prefix from u in the retained stages and f.pre have the
same origin and length 359, hence equal endpoints by the
residual-zero comparison of NonceLowerReceipt2752. Use its
specific headPrior before hiding the stages. The three searches
then refer to the first states of the chosen retained record.
Carry the bundle through paidSplitForward as well, or pattern
match paidOrdered directly in loggedPaidCallback. The old
paidSplitForward explicitly drops its final conjunct.

## Failure and winner

PaymentsB at T binds Arrived u h T after the step bound.
Retain it when applying completed-visit classification. On an
upper zero save Payment.Zero before zero.facts and on an owner
zero save the ring prefix and returned zero before projecting
FailedAt. In paidSplit the visit equality is exactly
compose, Stages.compose_eval, x.started.result clean and the
outcome field. This equality alone does not reconstruct either
saved prefix. Apply the classification to this invocation and
mask_failure with the pick supplied by selectPhys_some. The
last PaymentsB field is now the mask plan's failed proof.
Passing only the old existential visit equality there would
give the wrong type. follow_banked carries Past through retries
and skips. Selected includes this Past at the winning index.

Keep Past in loggedPaidHit until the winner argument. The
actual halt and buffer give salt via from_offer. Rewriting
by the panel salt and frame gives ans at this i. Rewriting
kept by ans and read_pick gives the active place, which implies
mask acceptance. Use Past.winner here before disposing of i.
Prod.ext on the salt and the toFin image of ans.trans word.symm
gives the ticket. None of these steps changes the retained
record. The conclusion remains conditional on completed-visit
classification, the common front construction and the exposed
catalog comparisons. This audit does not validate a Lean build.

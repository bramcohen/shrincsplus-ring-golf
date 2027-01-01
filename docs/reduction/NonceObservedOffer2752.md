# From observed owner success to a physical offer (R.13.4.3)

In SignerLog.Scan.TargetStages.Retry.A5 let x : Paid, launch : Launch x d w,
cut : Payment.RingCut x d w u, start : LocalSeek x.p (Payment.result x .ht0).2.2 b,
high : Stores.Menu.High (initialState legacy2752 .sign I) b.
For z : Zeros x.p and h : Hash assume

* vectorAt x.p (physicalZeros x.sk x.h x.p) x.h = vectorAt x.p z h,
* for all q with Ordered.publicAt x.p q, h q = x.h q,
* Ordered.observed x.p z h b U = some r.

Then observedOffer concludes HasOffer x.

Use firstSeeksWithRows on launch and the ready field of cut.facts. Apply
Front.receipts at that very front. Success already includes the prefix
split and selection for ReturnedOffer. In the failure branch its left
prefix terminates in RetryCut at the owner with index 49. Apply Front.mixedZero
with the focused oracle for z,h. The vector condition follows by
Ordered.focusedVector and agreement on public requests by Ordered.focusedSame.
Thus the focused search has no first success. But unfolding observed,
Ordered.checkedSome supplies the first success, contradiction. This uses
neither a selection from a different run nor equality of unobserved ranks
between the ordinary and physical menus. In the intended application z,h
are the unrevealed physical inputs of the new trial.

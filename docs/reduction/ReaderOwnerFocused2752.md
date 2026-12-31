# Apply the successful focused observation to each fitted offer

W21.194 uses the two parent commits b43b3f1af and 2006cacb9.
Transcribe NonceMixedAlignment2752 at c58949ece as confirmed for
the two receipts. In the receipt source fix a place p, common
start b, upper condition U, and e : Snapshot p with

~~~lean
Ordered.observed p (ordinaryZeros s.seed s.hash p) s.hash b U = some e
∀ o t m, e.present o t m → ExaminedRank s.menu s.seed s.hash p o t m
~~~

Assume bank inclusion and DirectGate.Fixed. For an actual receipt
at p take LocalSeek p (result l.x .ht0).2.2 b and the synthetic
high invariant from the same initializer. The conclusion is
AlignedOffer e (vectorAt p (ordinaryZeros s.seed s.hash p) s.hash)
l.x l.i. Substitute the place before using dependent snapshots.
Unpack Fits. Rewrite the trial key and hash in the attachment
and Keeps by Receipt.At. Signing.menu only changes payload, so
the fixed and examined facts still hold. Apply activeObserved
with enabled upper on the installed side and mixedAt for the
actual receipt. To recover e = endpoint p b e.after unpack the
ordinary observation with checkedSome, substitute its result and
reduce result and endpoint. Finally use examinedVector on each
present rank to get all eight equations. No appeal to success
of a separate ordinary reference or to typed synthetic output
is required.

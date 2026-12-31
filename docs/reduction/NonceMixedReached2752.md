# Reached offer and failure at the mixed reader

Apply ReaderPhysicalSynthetic2752 at eac0ad2db, last section,
and ReaderPhysicalPeer2752 to the actual owner return. Keep the
isolated trace premise separate. Write y for (Payment.result x .ht0).2.2.
With the same LocalSeek, High, vector and public hypotheses as
mixedLaunch, the intended successful interface is

~~~lean
theorem ReturnedOffer.mixedReturn (out : ReturnedOffer x v t)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    (agree : ∀ Q, Ordered.publicAt x.p Q → g Q = x.h Q) :
    ∃ a j n, good g ownerStop (.leaf x.p) b j n ∧
      Live.PairedHit x a b t j ∧ Back x.caller j 1
~~~

Extract the typed physical return from Selected.witness as in
ReturnedOffer.pairedHit. Start the mixed launch from the actual
firstSeeksWithRows at the very same RingCut. Both Fronts start
at u. Compose the physical pre and post with the original Front.pre
and compose the mixed left with the new Front.actualTrace and
Front.pre. Both exit PCs are resume addresses. In the typed case
use the Returned entry, in each Back case split the caller tree.
By exitUnique the left endpoint equals t. This contradicts status
zero, leaving exactly the displayed success data.

At a zero cut no fresh front is necessary. For the Front and
OrdinaryRows of receipts, assume the retained good path from
its z to t and RetryCut t .owner 49. Use zeroCaller and the three
owner cases to get the exit PC. Compare with the mixed left
prepended by Front.actualTrace at z. The status contradiction
now excludes one, so Ordered.noHit on the right proves
¬ first Ordered.zeroExit g b. This conclusion uses no mask.

For r.ForPaid x with r.Realized x.sk x.h take the callback's
own ReturnedOffer and Reached.exactReturn. Apply ReturnView to
get r.Returns at that endpoint, then mixedReturn and mixedControl
using hot_iff and covered. Thus the right endpoint is covered,
with exactly the reference presence and picks. Its Back one
and good prefix give Ordered.atOne. Given upper and validation
on all reads up to this prefix, checkedOne identifies its snapshot.
Permission alone is not the validation premise.

# Returning from a mixed tip

This is the tip step of ReaderPhysicalTraversal2752 and
ReaderPhysicalSynthetic2752 using NonceMixedTip2752.

Use OwnerWalkFor q z p s t u v n with the same left and right
stable words and the same physicalRun, and with modelRun at z.
OwnerWalk q abbreviates the diagonal. Held uses just the two
StableWords. The dry walk uses OwnerExit.stopped separately at q
and z. Keep BoundaryFor D with the original two constructors
using SeekingFor D and NewRowFor D. The old Boundary uses MenuData.

At Book.tipRunFor fix j and the same layout as Book.tipRun. Take
RootAnswers q z p and

~~~lean
∀ o : Fin h.count,
  (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val →
  Sides.ProbeReads q z p (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)) o L s t
~~~

The entry proof and owner equation give this term at j minus
h.count. Append.runBorn gives BornExtendedFor q z, both runs,
the subset and the charge bound. Book.appendTip uses the two
Results separately, with no hash in menu_update or apart's
conclusion. tipPreserves supplies both stable words.

In tipReturnFor use BothFor D with MenuMoves D. At the current
pair require both OfferAt proofs and the preceding two inputs
at q = x.h. Use AtTip.finish separately on the two Results.
Its tipControl already allows an arbitrary result hash. Origins.tip
uses only the left birth. Descriptors.tip and Directory.tip use
the two updates, their separate saved words and the two sides of
the walk. Move D by the two copies from finish. The equal twin
and left count follow from the extension and left stable words.
The original pop, returnTo, fresh and rankTip then produce

~~~lean
∃ u v len M, OwnerWalkFor x.h z x.p s t u v len ∧
  BoundaryFor D x h u v M ∧ M+(6+len) ≤ rank A c L s j
~~~

For mixedMenu a b with h = height x.p take the original left
and isolated right offer proofs moved through Held. Use rootAnswers
from public agreement. Obtain the possibly different starting bank,
History and OrdinaryRows from old.origins.history. Apply
mixedProbeReads to these with the current mixed data, vector
equality, left.entry and left.tipBound. No equality of initial
banks is needed. The diagonal specialization uses the two Front
offers moved by Held, reflexive answers and ProbeReads.single.

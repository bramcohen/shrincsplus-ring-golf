# TicketPaths and MixedControl audit, with a physical relation for 9.3.4

TicketPaths2752 at 128a746bef0022e6261dff4bcd38cf84ae6d7478
and MixedControl2752 at 2a0186e04e76aa43e3e1388278a60cd48486f2a0
both pass on paper. The following application uses the additional
supplier hypotheses of ReaderPhysicalAssembly2752 at a8a7db619.

## Checks

Receipt.At.shared gives equality of the entire BitVec 256 and of
place. Thus Paid.rowIndex reduces on both sides to the same low
limb divided by 2^29 modulo the profile height power. PaidOrder's
second field is exactly the WinningOrder needed by present.
Applying paidOrder separately avoids any identification of the
order witnesses. In related_observed the step from j+1 to j
uses only the chosen parent. observed_next has children on its
left, so rewrite forward in the two conclusions of down. The
branch permutation is identical for chosen and reversed for
sibling. At the top observed_top gives the two register fields.
The induction is valid also when top is zero.

ReaderPhysicalUnique.typedOnCommon and typedUnique both return
endpoint equality followed by length equality. Apply the former
to the two traces with the supplied intersection equation, or
the latter at the identical installed hash. Substitute the endpoint
only in Returns. ReaderPhysicalReturn.controlOfReturn accepts the
original realizations at their own hashes. This proves both
MixedControl statements without inferring equality of raw answers
from projected labels.

## A stronger observation for actual ticket paths

For a state s and a nonempty boolean list w define ptr s w by
starting at register x17 or x18 according to the first bit, then
taking the indicated component of Lower.children for each further
bit in order. For D = top (owner K) define TreeEq D s t by

    ∀ w, 1 ≤ w.length → w.length ≤ D+1 →
      ptr s w = ptr t w ∧
      s.getMem (ptr s w) = t.getMem (ptr t w) ∧
      s.getMem (ptr s w+8) = t.getMem (ptr t w+8) ∧
      Lower.children s (ptr s w) = Lower.children t (ptr t w).

This is symmetric and transitive componentwise. The last equation
at the bottom compares the two half addresses, without descending
into their marks.

Use any successful PairedHit as in ReaderPhysicalPeer, with
pre-callback states s,t and final typed states i,j. Then TreeEq
D i j holds. To prove it, first compare s to i and s to j.
For the single-bit lists use view.first, view.second at node
indices 2 and 3. The pointers agree by the left Done.snapshot
and by Roots followed by the right Done.snapshot as in
PeerView.observedAt. Induct by appending bits. Maintain at s
an At witness with node index n in [2^k,2^(k+1)) for length k.
Since h.count = 2^(D+1), for k ≤ D the node is internal, so
At.pair on view.lane gives the two child witnesses at 2*n and
2*n+1. The preceding children equality gives the same addresses
at i and j. At any length through D+1 the index is below 2*h.count.
The left layout gives the address range [0x104000,0x800000) for
the entire entry. Apply each Done.frame at offsets 0,8,16 as
in CallbackAt.tipChildren. The book row at n gives equality
of low and high between s and t by Cell.low and Cell.high.
For children use PeerView.copied at this At witness. On the left
use the offset 16 frame directly. This proves the induction and
the two comparisons, hence TreeEq D i j. In particular no premise
requires that the input digest chose this path.

For a receipt with payment Y, ReturnedOffer Y v i supplies its own
ChosenOffer by unpacking AtSelection. To compare v to i on all
paths use the diagonal pairedHit of this same ReturnedOffer.
Reached.exactReturn identifies its left endpoint with i. The
preceding argument gives Entry at every ptr i w by the At bounds
and alignment at the paired left state, transported through
pointer equality. Alternatively use the layout span and alignment
of each book row. The actual ChosenOffer.done.snapshot gives
the two root addresses at v. Induct on length as above. At each
already equal address use the Entry bounds at i and this actual
Done.frame to compare offsets 0,8,16 to v. This proves TreeEq
D v i, without identifying the two pre-callback states.

## Joining two fitted receipts

Fix a common source and active p, and choose the single reference
B and its returned path as in Assembly. For each receipt at p
use its own paid Y with original installed hash g and launch.
Obtain the arrival from the receipt's own RingCut and launch path
or use the same physicalLaunchGoal construction as in Assembly
with startupBanksOfPaid. Use eligibleCut and the original Fits
ReplayLive at g. The mixed run has left endpoint i₀ fixed by
typedUnique at B's cut. Its right model endpoint j has ModelRun Y
by prepending the actual front jump and permittedRun. Thus
TreeEq D i₀ j by the mixed PairedHit. Independently the diagonal
pairedHit for the receipt has ModelRun Y at j' and TreeEq D i j'.
Use typedUnique from modelEntry Y at Y.h to identify j' = j.
Compose with TreeEq D v i. This yields TreeEq D v i₀. Repeat
for the other receipt using **the same** B and left returned path.
Transitivity through i₀ proves TreeEq D v v' for the two actual
receipt offer states. These applications require the common
place and active source, not identical model starts across receipts.

For TicketPaths take R j a b to mean that j ≤ D and some list
of length D+1−j reaches a,b respectively. Use the two one-bit
lists at the top and append either bit for down. TreeEq supplies
address, word and children equality on this relation. The common
ticket aligns the chosen and sibling bits. This proves 9.3.4
for this relation, including the tip half pointers and owner
sibling words. It also gives equal offer operands at offsets
0,8 of the two roots. Together with OfferAt's position and tag
this equates all six potentially nonzero words of SignOwnerOfferHash;
use PublicAt for the common reply. Neither TreeEq nor Returns
compares the selected cache marks or winning bank by itself.

# Observe the mixed return at both endpoints

Use the notation of ReaderPhysicalPreview and ReaderPhysicalPublic.
The following is a postcondition of the successful mixed rule,
conditional only on its actual left and right paths and success
data. In particular it does not require equality of callback
states before the offer.

Use SuccessAt x a b in the mixed pairBudgetFor, unchanged. In
Origins.onHit the two responses can both be recorded at x.h by
ReaderPhysicalPublic. The right good path uses g. Keep the left
OwnerView from origins.view, both Roots from scan.offer, and Book
from Evidence.pairedBook. These proofs use the scan output and
frames, which remain available after separating the path hashes.
Keep the left Typed i and the two Done witnesses in this same
existential, and the right Typed j separately. Denote the two
pre-callback states by s,t and its height, layout, counters and
slot set by h,A,c,L.

## Left observations

Use the following smaller hypothesis list for CallbackAt.flags,
links, tipChildren, observedAt and halfAt in ReaderPhysicalReturn.

    h = Attached.Route.height x.p
    OwnerView x A c L s
    Done x.caller s i (x.h (query s))

For flags use Keep.offer at the empty set on done.frame. For a
link use Keep.offer at a singleton and apply extractWord32 to
offset 48, choosing the half by the boolean. For tipChildren
take the chosen pointer from view.allPairs, use addressBound and
ownerRange to put ptr+16 in [0x104000,0x800000), then done.frame
preserves the children word. At the top of observedAt use the
two projections of done.snapshot. Induct downward, replacing the
parent by the induction hypothesis in chosen and applying the
children equality just proved at that parent. At level zero use
it once more and rewrite routeHeight_eq by the height hypothesis.
This gives ownerHalf at s equal to ownerHalf at i for each owner
and side. No peer ModelRun has been used.

## Right observations

The mixed existential contains the five exact inputs to PeerView x
h A c L s t j, including Done at t with x.h (query t). Apply
PeerView.flags, links and halfAt unchanged. Its links needs Hot s
at the queried half slot and uses the common live metadata.
Its halfAt follows the same selected pointers from equal root
registers through the book, using only the right callback frame
after that. Thus for every slot z, Hot i z iff Hot j z by going
through s. For every hot half slot at i use the reverse left
flag implication to supply the missing Hot s, then compose the
reverse left link equation and the peer equation. Compose the
reverse left ownerHalf equation with the peer equation at each
owner and side as well.

## Return to the reference

Prepend the saved prefix from the fixed left cut state u. By
typedUnique for this prefix and the selected run in Preview,
i is the fixed reference typed endpoint. Therefore r.Returns i.
Identify h with r.height using their two route-height equations
and x.p = p. Substitute that equality before instantiating each
of the preceding comparisons at r.owner o. Compose r.Returns i
fieldwise with the comparison to j. For the conditional link
field its own hot premise on r.after gives Hot i by the flags
of r.Returns i. This proves r.Returns j, even if the actual L of
the new success was introduced by a different existential.

Applying this construction twice at a common right start and hash
g gives two right Typed endpoints, equal by typedUnique. The two
Returns at that common endpoint are the hypotheses needed by
Vectors.controlOfReturn with the original realizations. The
right model prefix before the chosen start need never run under
g for this argument. In particular no fabricated CallbackAt or
ModelRun for x at the mixed right endpoint is required.

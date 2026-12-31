# Changed quarter roots at 4.4.4.2.2

Conditional pass for §§1–3 of ReaderEndpointReplay2752 on
bramcohen/astra-w21-measure ab6d05fe6dd27be04860eed13e0a53af09a082c7.
This checks the cache step under the two realized prescriptions and
index separation, excluding the construction of these realizations,
the outer traversal and any inference of equal captures.

The threshold is exact by quarterSlot and halfSlot in
SignLogA5MenuSlots2752. Meta concerns the low nonce or the two
pointers only. Keep the two Small mark bounds independently.
Copy the flag proof in SignLogA5MenuCache2752 using otherSlots
from ReaderOwnerGrowth2752 since newFlags there is private.
The paired insertion lemma needs just the implication
`20 ≤ x.2.val → other.1 = pair.1`. At an old cell rewrite
with the two Unchanged proofs and apply Meta.mono. At the new
cell use Done.links before Meta.mono. The consumption equality
uses only cold membership, so weakening the root premise has
no effect on the step debit.

## Frozen operands for half cells

One subtlety in implementing §1 is that halfFill s reads *other*
cells through pointers in s. Unchanged at the half alone would
not preserve its defining fill. The following form needs only
the unchanged half at the transport step.

For each side fix the initial a, header H and hash q. At a live
half (o,i,k) retain the two witnesses l,r of History.halfStored,
their live memberships and pointer equations. Define F independently
of the current memory by

    ⟨H, parent o.val i.val, 0,
      (quarterFill a H o.val i 0 l).node q 0,
      (quarterFill a H o.val i 1 r).node q 0⟩.

Store the root and mark equations with F at degrees 0 and
degree a 0. At creation these follow from the two ordered load
equations and each side's own quarterStored conclusions, exactly
as in §3. At transport extend both memberships, use Unchanged
at 48 to preserve both pointer components and use root and mark
for the two loads. To recover the original halfStored conclusion
at any later state, rewrite the two pointers in halfFill, then
use the two *current* quarter equations for the live children.
This identifies halfFill with F by congruence. Thus no recursive
predicate over the heap, cross-side comparison of operands or
equating a stored degree with a new request degree is necessary.

At each side's fixed visit index the induction from seven down
uses exactly the predecessor of that side. Equality of the
projected value at zero at the half lifts to equality of triples
by smallWalk and limbsUnique as in ReaderPhysicalCold. Neither
this induction nor the cache relation gives equality of the
quarter operands across sides. At a warm quarter no request
is needed. Its own equation supplies exactly the operand of
that side's subsequent half. At a warm half no child is called.
The two bypass tests agree by hot membership. On a miss the
two quarter slots have different j components, even when l = r,
and their addresses are disjoint from the half. Therefore both
live child equations are available simultaneously after the
second quarter, including through the spill. This verifies all
four branches with the stated costs and order of insertion.

# Rejecting a blocked pick in the paid acceptance mask

This is the final case split of PR #683. The supplied trial x has
no offer. Its physical Launch, arrival, RingBackground and
CanonicalUpperTable are at the earlier pick. Put C = paidBase hb
input. Let G be the actual focused owner hash defining C.ownerExitOne
at the Y block of x.p, and let c be the owner carry read by Uo₀.

## Owner failure at a physical ring cut

For any Launch and RingCut of x, suppose x has no offer, LocalSeek
and High hold at a synthetic start b with the actual carry, and
the physical vector and public replies agree with those of a
supplied hash G as in Front.mixedZero. Then

    ¬ Owner.first Ordered.zeroExit G b.

Use cut.facts and firstSeeksWithRows for this very launch. Apply
Front.receipts as in observedOffer. In its selected branch the
same witnesses construct HasOffer, a contradiction. In its retry
branch substitute the returned stage and give Front.mixedZero
the physical path, retry cut, ordinary rows, LocalSeek, High,
vector equality and public agreement. This proves the negative
exit directly, without a successful Checked observation.

## Rejection in the installed mask

Apply Payment.chain to the physical launch and arrival. On Zero,
canonicalUpperZero proves the W at exactly that layer, which is a
disjunct of rejectedAt_decisions. On RingCut, canonicalOwnerCarry
identifies c.val with the actual final carry. The one joint start
supplies LocalSeek at c.val and High for focusedEntry input x.p c.
Transport LocalSeek by the carry equality and use the owner
failure lemma at this b and G. The two zeroExit definitions
agree by reduction, so the result is precisely ¬ ownerExitAt.
The fourth disjunct now gives rejection.

## Ordinary inactive vector on the shared draw

The physical-to-ordinary vector half is available at the installed
draw itself. Under off at p, the compiled menu has RecordsLeaf p:
each qualifying low ring read has the extraRecorded witness
p,off,ring and its position and low-degree facts. Use the actual
attachedExpanded and lastKeeps for this triple in inactiveVector.
For a FirstTrial of an earlier word, firstVector and the trial's
key and hash identities transport this equation to x. This step
does not require an Offered or observed witness at the inactive
place.

The remaining vector half compares those ordinary data to G. It
suffices that G agrees with the ordinary hash on the low ring
arguments and agrees with the relocated ordinary words on the
canonical quarter arguments, by LeafStable, leafLabels and
vectorAt. Public agreement is a separate pointwise condition.
These are the focused hash comparisons in PRs #679–680.

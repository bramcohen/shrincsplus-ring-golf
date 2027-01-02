# R.12.1 — install the posterior mask before ordering

## Approach and estimate

Use the tagged failure mask as the accepted field in DirectData.
This gives the digest identity on all message cells without requiring
an unobserved place to be a reached winner. Keep the winner route for
untagged members if needed. This changes the chosen source. It does
not prove equality for arbitrary winnerOrdered data.

All figures are exact by source inspection at 0e4062905 for the
decoder and a26965a5ae for Nonce. Estimated extra probability charge
zero, since this is a pointwise identity.

## The word lemma

Fix a usable f and scan pair u. Put A = BankHistory.acceptedAt f.
Let t be the carry returning Top.markFor u at the final position
digit, ignoring the other arguments as in ReaderTagLeafProjection2752.
For every 256-bit y the following holds.

    decoderP point2752 (quietScan t) f y =
      (pick (mark u) y).bind
        (fun p => if held A p then some y.toFin else none)

First compare Uniform2752DigestLayout with Uniform2754DrawPDigest
and Uniform2754DrawPLayout. Both use the same limb split of y.toFin,
with bounds 12896, 16773, 33546 and combined limit 5713 · 75723.
The former restricts its old parser before splitting the quotient.
On failure both tests reject. Otherwise write the combined quotient
as token + 75723 i with i < 5713. Both layouts compare token.
To check the place, call the two rejoined coordinates a < 4992 and
b < 2160. The rectangle index obtained by the inverse takeLow maps is

    a + 4992 (b + 2160 (i mod 29)).

This is MapP.flatten since 4992 · 2160 = 10782720. Both rectangle
maps apply Alias29.point to that index and retain i div 29 as a
label. The other two position digits pass through in the same order.
The final transposition of token and the 16773 component in permute
versus arrange has no effect on the compared token or the place.
Thus the token test in Draw2754P.check is exactly the test in pick.

For strong f, postedMasked.m.allowed unfolds to Census.keep of the
four failure sets by Alias29Sampler. For usable nonstrong f,
Uniform2754FinalPDraw.good uses the bare mask and then membership
in Wide.data.s. Alias29ExternalWide.ofFailures gives that same keep,
including top. This is precisely A. Finally numberOf is toFin and
screened returns the original number on success. This proves the
word lemma in both branches.

## Build the row

Use e = freshAtMember t₀ with the transported MemberTab. For its
positive tag b use f = F (T.tagKey b), specifically the **fresh**
tag. Set the row salt and game by posteriorData and set accepted at
t₀ to A before paidOrderedData. Do not subsequently call winnerData,
which overwrites this field. The start proof is the same start_write
calculation as posteriorStart. The full salt survives by posteriorSalt
when the head is computed from that word. Input ordering, catalog
insertion and compilation leave the accepted predicate at the supplied
value (directSource installs d.accepted). Recompute dependent rows.

Use the normalized top pair with fallback (0,0) and its actual
packetKey, as in ReaderTagLeafProjection2752. On the same top
footprint the spliced and shifted rows have this pair. For any
salt-message key use the actual ordinary word, via message_eq when
passing to the trial. Apply the word lemma. The posterior observation
is this decoder on that word by the fresh row construction. Hence
funext gives the digest premise of posteriorOpening for the modified
source. Rewrite the game with the selected quiet slot, the starts
by start_write, and transport the head by freshAtMember_head. This
proves opening equality as functions, including none. It uses no
restriction to reached messages.

## Consequences and remaining gaps

For a fixed winner source, the word lemma instead gives an exact
criterion for digest equality. On the image of successful picks
over actual message cells, Wins and A must agree. Necessity follows
by comparing some y.toFin with none, and sufficiency by cases on
pick. PrefixMask alone does not imply this criterion on unused cells.

For the changed source use issuedEvidence_of_prefixMask directly.
Prove each reached winner avoids the four failure sets and each
Before witness belongs to their union. These are exactly the two
PrefixMask clauses after unfolding keep. Alternatively on relevant
draws use OfferFailureAtDraw.mask with BoundedFailures and active
inclusion, **only** after reconciling its old member key with the
fresh tag mask. Mere equality of eligibility bits cannot transport
the four sets. The required dispatch cuts, winner liveness, actual
top and message transports, and stability of the changed source for
Room and the desk are integration gaps. A winner-specific supplier
cannot be carried over by reflexivity.

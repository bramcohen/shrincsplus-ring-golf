# R.14.1 — direct sampler by completing an injection

Paper realization for RoomDirectLawConsumers2752. Signatures measured
at a26965a5ae (PointOwner, stripPrefix, liftedMove2752). All counts
are exact finite counts. This replaces the all-row mask construction
in ReaderRoomMarginal2752. Even the intermediate table need not have
an attached gate. Use the same pinned data and menu choices there,
including constant one and two, and the normalized posterior of
ReaderPosterior54Repair2752. This is for that choice of reader only.

## Coordinates

Fix halves and, via stripPrefix, fix the prefix, tag ticket, raw
ticket and coin ticket. Keep these coordinates throughout. Vary the
ordinary table h, decoder index n and independent replacement table z.
Let B be the full product of seed and salt functions. For each h and
b in B, take C(h,b) to be the subtype of indices decoding to b
(project away everything else). By projected_count on that projection
and ker_seed_salt_mass before summing salt,

    card C(h,b) * card B = dk.N.

Clear denominators over the rationals then cast back. This holds
for every h including unusable ones. Since B contains the pair of
zero functions, cancel its positive cardinal to identify each size
with K = card C(zeroTable,zeroPair). Choose equivalences C(h,b) ≃ Fin K
once. Thus (h,n,z) ≃ (h,b,k,z). The inverse takes the underlying
index of the inverse equivalence at k. Its subtype proof restores b
and subtype extensionality gives both round trips. No selector or
posterior bit is retained separately.

Use live = range of liftedMove2752. Pull the template back along the
unique preimage. On this range the ordinary table is h by
liftedMemberTab2752 and the decoded pair is b by freshAtMember.
The raw input is preserved by base matching. Use the ordered mask M
of that preimage, transporting to the winner by the ordered identities.

## Recovering the mask from an intermediate table

For live sources with common fixed coordinates and b, suppose g agrees
with each source h outside its **own** M on D. Their masks coincide.
Here is the two-source argument. Use extend D ∅ g as a common hash.
At each source separately apply protectedReads to its own attachment,
bank inclusion, fixed and undo packet proofs. This gives scheduled
and direct agreement to the common hash. Apply offersOffMask with
the source Fits proof and those same structural premises. Its left
side is the table, requests and quarter predicate evaluated at the
common hash. In offers the start and higher fields are overwritten.
The remaining fields are seed from b and the two constant replies.
Thus these left sides are identical for both sources by structure
extensionality. Use pointAt_offers at each source for the right sides.

For the other mask inputs, use the same common hash in the replay
of ReaderRoomMarginal2752. In particular use the auxiliary H from
pointCacheOffMask (old gate table on D outside freeP, common hash
elsewhere). Its pass implication follows on the exceptional set
by the premise on g and everywhere else by definition. Thus
Ordered.passZeros gives common zeros. The protected scheduled and
direct reads give the common undo packet and scan results. Use
the deep label replay and the middle source-list comparison of
#577. With the common quarter predicate this gives the same extra
recording test. The base predicates are fixed. Compare deep kind,
decode and gen, then the four family decode and prescription tests
as in ReaderRoomMarginal2752, using disjointness to remove gateAt.
This proves equality of freeP restricted to D. Neither source has to
agree with the other outside its mask before this argument.

## Live injection and completion

Exchange h and z exactly on M, obtaining (g,w). Exchange each genuine
seed or salt address in g lying in D with its corresponding word of b,
obtaining (v,d). Use just seed-form locations and the salt range of
ReaderColumnInputs2752. Injectivity, disjointness and separation from
installation requests there make the second exchange involutive at
fixed ticket and halves. Return (v,d,k,w) in inverse coordinates.

Equal outputs recover (g,b,k,w) by decoding and undoing the second
exchange. The preceding comparison now gives equal M. Undo the first
exchange with that common M to recover h and z, then recover n using
k. This proves injectivity on live pairs. In particular the comparison
takes place **after** undoing the genuine writes.

On M, originalAt of the output reads g = z since all installation
requests and genuine writes are off M. Outside M it reads the original
installation with only the genuine overwrites, since g = h there.
ReaderColumnRepair2752 identifies this with the installed fixed table
there. Hence output originalAt is precisely the required overlay.

Within the fixed coordinates let U be all pairs, L the live pairs
and V the image of the injection. The injection gives L ≃ V by
restriction. Both complements have cardinal card U minus card L.
Choose any equivalence between the complements. Use the injection
on L and that equivalence elsewhere, inverting by membership in V.
This is a permutation even for empty L. Reassemble across fixed
coordinates and stripPrefix to get π on E × Tables D preserving coin.

Set sample i j e z to originalAt of the row projection of π(e,z)
at i,j. The live computation proves live_eq. For law restrict π
to the requested coin and table fiber. The target splits by pairing
its row subtype with the unrestricted final table w. The inverse
pairs them and applies π⁻¹. Taking cardinalities gives the exact
factor card (Tables D). This supplies directLaw on the specified
data conditional on the posterior count, matching, attachment and
menu comparisons above. Their Lean integration and the separate
release and pricing obligations remain open.

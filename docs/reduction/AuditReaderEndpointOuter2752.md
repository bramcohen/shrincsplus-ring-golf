# Checking the outer endpoint comparison

Conditional pass on §4 and the deterministic trace implication
of §5 of ReaderEndpointReplay2752, bramcohen/astra-w21-measure
5fa590f48f7301b56bfe2712951f71f6a93b721d. Assume the clear starts,
common inputs, public replies and the separated realized schedules
of that note. This review does not construct the box or its law.

## Exact use of roots

Use the namespace and opens at common in SignLogA5MenuRoot2752.
Factor the existing proof after the first two lines as

~~~lean
theorem commonLoads (la : OfferAt p s) (lb : OfferAt p t)
    {x y : Slot h}
    (first : Signer.MenuChain.load t (addrOf x) =
      Signer.MenuChain.load s (addrOf x))
    (second : Signer.MenuChain.load t (addrOf y) =
      Signer.MenuChain.load s (addrOf y)) (g : Args) :
    query t g (addrOf x) (addrOf y) = query s g (addrOf x) (addrOf y)
~~~

The words at zero use the final limbs of both triples, word one
uses the common position, words two through five use the remaining
limbs and all later words are fixed. At the call in ReaderOwnerMenuPair
use commonLoads with post.root x hx dx and post.root y hy dy.
Here dx and dy are exactly the two inequalities after ex and ey in
ReaderOwnerSides.bothBorn. Keep these inequalities in the weakened
version. The other direct uses of live root equality for the two
children in SignLogA5HalfChain and ReaderOwnerHalfChain are precisely
the ones replaced by the ordered independent loads in §3.

For the outer Book replace just its cache field by EndpointPair.
The Rows field in SignLogA5LiveRows is independent of Paired.
At append retain ResultPair.links and the two actual results with
equal replies. The proof of Row in SignLogA5TipAppend only uses
those projections, including the same plan at offset 28. The
resume length calculation uses equal plans and both pass registers.
The cache step is move with the two keep proofs. For the non-tip
updates in LiveScan, MatchGrow, ChildKeep and LinkCommit each cache
transport already gives both Keep proofs. For callbacks and reload
use unchangedAnswer in BucketReads, restricted to the cache span.
Each restriction includes the flags, even for cells outside L.

The payload operations marks, nonce and children in SignLogA5CacheReads
use just the two Small proofs and Meta. Thus both Lane constructions
in LiveLane go through with the weakened field. In particular each
nonce agrees through the low projection. There is no need to compare
the two saved marks to discharge an offer bound. The same applies
to pairedBook at the current head in BucketExit. Use its weakened
version only for the common control and two current observations,
without synthesizing the stronger PairedHit.

## Order and scope of replay

A convenient index for each traversal continuation is the unconsumed
suffix of the reference list of first insertions. Keep the invariant
that the consumed prefix has no duplicates and its finite set is L.
A cold test consumes the first entry of the suffix. The left run
specifies the entry by its actual slot and the induction uses both
flag equivalences before looking up the right prescription. Freshness
extends nodup. A hit consumes nothing. Within each insertion the
ordered request indices come from the two operands and decreasing
degree, with the two child visits preceding a cold half. Hence a
common insertion sequence determines the common ordered indices
even when packet addresses differ. If an implementation logs requests,
emit that inner sequence at the cold branch, not at a warm reuse.

At an empty bucket or a resumed head pass the resulting suffix to
the continuation unchanged. At a terminal head the fixed reference
has no subsequent visits, so the suffix is empty by the reference
factorization. This last conclusion uses the specified terminal
trace. Set equality alone would not imply it. For the reverse
comparison take the newly established trace as reference. For
each visited index the original table already realizes its original
prescription, so the same proof applies. This is a statement about
two realized schedules. It makes no assertion about arbitrary
unprescribed right replies at an index outside that trace.

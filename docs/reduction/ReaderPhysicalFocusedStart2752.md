# Indexed child return to the ordered root strip

This is the single-state specialization of SignLogA5RootStart2752
and SignLogA5RootPair2752 at d6e732d35. The ordered directory
comes from SignLogCapDirectory2752. A5.Directory alone only
asserts membership and key correctness. Its definition does
not require completeness or order. For instance with a nonempty
live child and every head cell zero the empty lists satisfy all
its clauses. Do not recover the model list from this assertion.

## Inputs

Let L,R be the two successful untruncated label lists of
RootModel.rootOf_order_eq_stopped at i = 0. Let n < stopStep L R,
j = source 1 n, k = peer 1 n, C = bump c j 1. Take

    row : IndexedRow h A c b s j m r
    d : Drawn C 1 n
    step : (word s (framePtr 1) 24).toNat = n
    zero : word s (framePtr 1) 28 = 0
    lay : Layout h A C s
    heads : HeadRoom s
    rest : Resting h A C s s 1

and the two control equations of ReaderPhysicalFocusedEmpty2752
at s, plus positive offer count and zero x26. Let X be the
label at index n/2 in L for even n and R for odd n. Take Y
to be R.take (n/2) for even n and L.take (n/2+1) otherwise.
All accesses exist by expanding stopStep. The post-insertion
counts of source and peer are n/2+1 and Y.length by d and
these same inequalities.

Put tag X = rootTag (BitVec.ofNat 64 X.val). Require

    Bucket.Record s (supplier A n) X
    Bucket.Directory s (cells (headPtr s k)) tag ps ends Y
    ∀ i, ∀ z ∈ ps i, At A C k z

with Bucket = Alias29.U2752.LogHeads.Bucket. The first premise
uses the just-written record. The other two concern only the
opposite child. The source directory will be needed again on
the next half-step.

## Construction

For arbitrary hash g and place a obtain u by a physical prefix
of length at most 15, with memory unchanged, such that for
i = tag X we have

    Reload.BucketState h C u u (ps i) (ends i)
    RootCarry h u u n
    Resting h A C u u 1
    u.getReg .x26 = 0
    Bucket.Record u (u.getReg .x20) X
    List.Forall₂ (Bucket.Record u) (ps i) (Bucket.group tag i Y).

Use IndexedRow.root with Control replaced by the two equations
at s. Indeed d.fromCount and bump give c j = n/2, so row.tag
already names supplier A n. Construct readyAfter as there. Use
RootInput.prepare with that same replacement. In headLane
drop the height equation and its rewrite by x.rootTree_eq.
The new link equation is precisely what is needed after
congrFun of AtHead.mem. All remaining fields use only the
actual row, draw and layout. Keep go, f, sup, lane and ports
from prepare. For the prefix duplicate this **same** go in
OwnerWalk.ordinary g a with cursorStable of the identity on
memory supplied by f.mem. The outside test is by f.pc and
cases h, the pc equality is rfl. Take walk.physical. Transfer
the count by walk.left.quiet.number and x26 by f.regs. Use
the duplicated off proof in rest.off and the construction of
carry in rootPair, using headField f for the step. The two
OffCursor proofs also transport the table counts. OfferAt and
the target are unchanged by f.mem.

Use lay.off with cursorLive's underlying inventory transfer
(off_frames on the diagonal of lay.inv). Then supplierAt and
the live premise give Occupied for the supplier and each item.
Use sup.source to replace x20. With the diagonal frames apply
common_tag to sup.tag twice and sup.source twice, as in
rootSelect. The selected rootTag equals i by the low limb of
the supplier Record transported by f.mem. At i take the
directory contents. Its chain transfers by chainMove because
f.mem keeps every pointer and the head base. Apply scan_at
with sup.child, sup.start and the equality from common_tag.
Duplicate this single chain and lane for BucketState. The
other paired equalities are reflexive. Finally transport the
contents labels pointwise by f.mem. Bucket.Record is precisely
Carries of ReaderPhysicalFocusedStrip2752.

## Order equality

Use the temporary Orders.Root with left L, right R and
agree = rootAgree 0. The tag values are residues modulo 128
since 128 divides both 2^64 and 2^120. Thus Agrees holds by
Fin.ext_iff, BitVec.toNat_ofNat and Nat.mod_mod_of_dvd.
Use Agrees.even or Agrees.odd in SignLogCapAlternation2752
with index n/2. Reducing the successful getElem? gives
exactly group tag i Y mapped by pack (X,·) or pack (·,X).
The Forall₂ conclusion therefore enumerates this entire block
in order. Induction on t using disc at t+1 and map_append
identifies the flattened blocks up to t with the mapped disc.
Use t = stopStep L R, then take the offer limit once via
rootOf_order_eq_stopped. No full-width child hypothesis is
necessary.

This leaves production of row and the ordered directories
through the lower walk. The 15 steps start after insertion.

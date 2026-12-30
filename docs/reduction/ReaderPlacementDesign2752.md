# R7 — Lean interfaces for the four placement checks

Read with [Physical places](ReaderPhysicalPlaces2752.md).
The schedule used here is [ReaderSchedule at 39a2236471](https://github.com/bramcohen/shrincsplus-ring-golf/blob/39a2236471f4b2ebfde5c333a62a3ee766a9d97e/src/Uniform2752ReaderSchedule.lean).
The five required modules there retain the earlier placement results.
This note describes the constructions and goals for transcription.

## 1. Filter the header before constructing candidates

Use a witness p that the 48-bit position is the widening of a
valid packed leaf tuple, unique by injectivity. Write p₁,p₃
for its decoded leaves. By the [profile computation](../../generators/sign_image_2752.py#L262-L268)
let a=[960≤p₁], b=[312≤p₃], profile=a+2b and n=2^(4+a+b).
Use n owners, 2n half sites (row 0), 4n quarter sites (row 1).
In particular profiles 1 and 2 have the same number of owners.
Use the two bits separately in the exponent. At n=64 the
quarter limit is 256, so compare the site value in naturals.

Let A(r) mean that such p exists, its block is active and the
site is in range for this row. Set [M.kind](../../src/Uniform2752CoupledMiddle.lean)
by these disjoint tests.

| Kind | Necessary and sufficient |
|---|---|
| unary | A(r), degree.val < 7, nonce = 0, y = 0 |
| half | A(r), row.val = 0, degree.val = 7, nonce = 0 |
| none | neither test |

For unary, build e : Fin 7 from the strict inequality. By
field equality the record is [Wire.unary](../../src/Uniform2754CallsAddress.lean)
on p's widening, row, site, e and x. Conversely that constructor
satisfies the three format tests. This is the point at which to
erase y. The broad packet classifier alone does not justify it.
For example changing y from zero to one leaves the list [x]
unchanged in M.ops under a degree-only test, while Ring.unique
separates the packets. The same problem occurs for nonce.

Keep Q.isQ on valid quarter sites with degree seven and all
five nonces, even in inactive blocks. Give kind none the empty
candidate list, selU none and dummy selections. Use the
next-degree and two quarter-zero candidates of Physical places
§4 in the other two cases. For a decoded query obtain the Ring
by MData.dec_enc or Q's corresponding packet equality and use
Ring.bound before Ring.unique. A simultaneous decode would give
one record with degree seven and row one passing one of the M
tests, impossible. This supplies hQM of fams4_disj.

## 2. Cell sets and exclusion of framed and padding queries

Use predicates on Query first. U₀ is membership in the physical
upper blocks of §3, including the entire classified chain domain.
R₀ is membership in some Bₚ of [Physical menu](Uniform2754WorkerThreePhysicalMenu.md)
and Q.decode = none and M.decode = none. The [positionOf](../../src/Uniform2754TransportBottomDriverOuterServiceAddress.lean)
definition includes every Ring at that widened position. Thus a
unary-shaped Ring there failing y or nonce belongs to R₀. A
query at an invalid position need not belong to any Bₚ.

Both predicates imply q.1=0 by construction. For each predicate
P use [Bank.included](../../src/Uniform2754ImagesDomain.lean) to
prove {q | P q} ⊆ ↑Bank.book. Apply Set.Finite.subset to
Bank.book.finite_toSet and take the resulting proof's toFinset
noncomputably. Export the membership iff using Set.Finite.mem_toFinset.
Use that iff for RData.cells and UData.cells throughout. No
enumeration of 512-bit buffers enters a kernel calculation.

Prove alongside the membership iff the stronger low-byte facts

    U₀ q → low q ∈ {0,4}
    R₀ q → low q ∈ {0,4,231}.

At tag zero use the classifier's key priority and the separate
owner kinds 5 and 6. At tag four distinguish layer zero from
layers 1 through 3. The remaining ring case has row field ≤1.
These cases prove hU, hRU and both Shape fields, and hRq is
the exclusion in R₀. Keep the low-byte facts. [Shape](../../src/Uniform2752CoupledDisj.lean)
alone allows both 3 and 255.

## 3. SitePlan specialization

Use K=Empty and siteOK constantly True. Then AllSites holds
even off the active tuples. Physical range checks stay in the
address predicates, availability and recorded data.

Define the grant and release tests first on lists of
[Entry](../../src/Uniform2752ReaderEmpty.lean), reading the
ticket in an issue entry. Specialize each history-dependent
field of the four families by precomposition with
es ↦ es.map (annotate o). Define SitePlan.other on an entry
list t, query q and **supplied** word w by dispatching to the
same four answers using t. Return some w if none decodes.
Concretely use the Q test with both entry-based zero releases,
the M pick using entry-based hiddenness, the recorded test
and the U test with entry-based availability. For M, the
Skipped predicate is the existential over variable sources
with that hiddenness. The match test and candidate order stay
fixed. This gives an answer on arbitrary entry lists, even
ones not produced by a common o.

At fixed H,o take Δ=s.layer H o and bg=s.sheet.background H.
This is the selector at a framed query and the base background
elsewhere by [Sheet.backgroundFor](../../src/Uniform2752ReaderSheet.lean).
Thus hb is definitional. Prove ho by function extensionality on
es,q,v. If no decoder succeeds both sides return some (bg q).
Otherwise use gateAt_some, fams4_disj and uniqueness inside
the selected decoder. In each of the four cases its ans ignores
the view. The Q, M and U tests reduce to their definitions on
the annotated history, and the recorded test is independent
of history. In the M case use equality of the find? predicates
by propositional extensionality and proof irrelevance. This
establishes equality even if the gate's existential choice and
the explicit dispatch use different proofs.

For [SitePlan.Clean](../../src/Uniform2752ReaderSites.lean) take
an arbitrary t,q,w. A nonempty frame supplies a message query
by the definition of frame. Its first [word](../../src/Alias29MessageWords.lean)
is 3. Padding is padQ with byte 255. By §2 either byte excludes
R and U and differs from 231. These are all three premises of
[gate_none_low](../../src/ReaderGateDisj2752.lean). Equivalently
use qdecode_none and mdecode_none with the two nonmembership
proofs directly in the explicit dispatch. It returns some w.
A hardwired base background in that branch would fail Clean
for arbitrary w. Now apply layer_eq to obtain the schema
identity. The grant field of layer is constantly false. Access
is recomputed from the annotated history in available and other.

## 4. Finite placement and genuine words

Use [book_sub](../../src/Uniform2752RunDomain.lean) followed by
the inclusion of runDomain2752 adv in the finite footprint Dm.
Use the subtype of this finset as the schedule domain. A
classified input has first component zero by the wotsChain
parser, hence lies in Bank.book. Lift allSched sk by extension
outside Dm as in Physical places §1. The reads hypothesis
requires agreement where every class index is earlier, including
unclassified cells. Outside Dm both extensions agree by definition.
The induction for placeUpTo_succ uses the two lifted swap targets
for k<n, and idStep otherwise. Thus Sched.sum_placeUpTo is
available for the finite table with alphabet BitVec 256.
For fixed unclassified assignments restrict the equivalence to
their fibre via placed_off, also applied to the inverse image.
Use Equiv.sum_comp on that restricted equivalence.

For [PlaceFill](../../src/ReaderPlaceFill2752.lean) take gd from
gate_disj4 with RecShape and UpShape. Let I give the genuine
replies including the bottom seeds. The hs premise of hI_of_seed
always takes the seed alternative here. Indeed deepAt_some
gives cellVal c=q.2.toNat and a bottom packet has byte 231.
In [Gen](../../src/Uniform2752PlayerPathReal.lean) the salt
and coefficient alternatives have bytes 2 and 1. Hence
[Bottom](../../src/Uniform2752PlayerPathPolicy.lean) gives
a second packet representation at row 45 and degree 35.
Lift equality of the packet values by Fin.ext, then apply
[packet_indices_eq](../../src/Uniform2754TransportBottomFields.lean)
to the two representations. Their row and degree values agree,
so use AllSites and
[kind_seed](../../src/Uniform2752LocalTop.lean).

Take hI=hI_of_seed gd hs with the fixed parameters. At every
nonfree q prove T q = placeT fams Δ bg sk I q from the installed
record identities of Physical places §5. At Gen use the
installed I equality and hI. Else a deep cell must be prescribed
and nonseed, a gated cell must be prescribed, and the residual
case uses bg. These implications follow by contraposition from
the two summands of N0 and the removal of Gen in freeP.
Apply the reverse direction of place_fill_iff to get both
Place and agreement at Gen. Package T with these proofs in
Placed and use placeIndex_read. The resulting free array is
literally the restriction of T to freeP. This supplies a
pointwise coordinate identity. Its distribution still uses
the separate same-draw transport argument.

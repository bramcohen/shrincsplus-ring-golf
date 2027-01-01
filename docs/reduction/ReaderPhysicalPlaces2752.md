# R7 — placement on the physical grid

This supplies the paper bridge in [VacuityAudit7 §2.3](VacuityAudit7_2752.md)
pieces 1–5. Use [PlaceLayers at 42b8a3901b](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42b8a3901bc46127e1c6f6fd533dcffe162378ee/src/Uniform2752ReaderPlaceLayers.lean)
and its ReaderProgram, ReaderSchedule and ReaderPlace dependencies.
They are donor sources, absent under those names at 4ac61fdd5.
Use [GridData](../../src/ReaderGateDisj2752.lean) and
[Place](../../src/ReaderPlace2752.lean) on main. Fix a supported
preparation as in [ReaderMixture](ReaderMixture2752.md). The
deterministic construction needs the recorded physical data and
the distinctness of examined labels within each active site and
degree. It does not assume the distribution of the final table.

## 1. Restrict the scheduler once

Write s=allSched sk, n=total. Take D containing Bank.book and
the other required footprints. Every classified query belongs
to D. Indeed clsK can return some only on wotsChain. Unfold
[classifyQuery](../../src/Uniform2752PacketClassifier.lean).
The frame and nonzero block-index branches give none after clsK.
In classifyWords the wotsChain branch requires tag zero. The
unpacked low word has the same residue modulo 256 as the whole
buffer since 256 divides 2^64. Thus q.1=0 and Shape q, and the
query belongs to the one-block book. This includes every payload
in a classified header class, also the unused HT0 trees.

Write ext x for extension of x on D by one fixed function outside.
Define sD on the subtype of D with n unchanged and cls by coercion.
For k<n use d0 k and tp k (ext x) lifted by hd0 and htp and the
preceding containment. For k≥n use the lift of d0 0 in both
fields, since n>0. The reads field follows by subtype extensionality
and s.reads. Inside D use the input agreement, outside D use
reflexivity. On k<n both swapped points are inside D. For q inside,
case split on equality to the two swapped points, using subtype
extensionality. Outside neither can equal q. This proves

    ext (sD.placeUpTo m x) = s.placeUpTo m (ext x)

by induction on m via placeUpTo_succ, with the identity step for
m≥n. Now sD.sum_placeUpTo applies to the finite table type.
For a fixed assignment of all unclassified words use the same
equivalence restricted to that fibre. The forward map fixes those
words by step_off, and applying the forward identity to the inverse
proves the inverse does too. This version allows installed PRF
words. No assumption of uniformity on overwritten cells is needed.

The swap maps the old true-packet coordinate to the displaced
distinguished cell. Use this induced bijection on the complements.
If a preparation instead ranks both complements in increasing order,
reindex its free array by the composite of the two complement
bijections. This preserves its product law. Pointwise equality
without that reindexing need not hold.

## 2. True packets from indexed data

For each layer, tree, leaf, chain and step in clsK's ranges write
k=idxL l t lf c st. These indices are a disjoint enumeration of
[0,n). To invert, choose the layer interval in order 3,2,1,0,
divide the local offset by perTree and its remainder by perLeaf,
then use the unique interval [offL c,offL (c+1)). Strict growth
follows by offL_succ and widthL≥42. The last interval ends at
perLeaf. This proves uniqueness without reducing total steps.

Use the raw indexed words r at [Images.Address](../../src/Uniform2754ImagesAddress.lean)
and one word w k per class. Define co at leaf lf by coefsOf and
joinAns from group lf/12 using its grpCalls words in increasing
order. Define X(c,0)=startOf co lf c and

    X(c,st+1) = chainNodeOf (w (idxL l t lf c st)).

Suppress l,t,lf in X. Let ends be the ordered final X of earlier
chains on this leaf. Define P k = stepL l t lf c st ends X(c,st),
using pairL exactly, including its layer schedule and short first
chain at layer 3. These closed formulas do not refer to sk.

Here is the trace proof. On the placed table assume each indexed
PRF request returns r and every classified kth query returns w k.
In refreshL the current group is requested at lf divisible by 12.
Every call number is below grpCalls by seqM, the group is below
nGrps by lf<htN, and treesL agrees with Images.trees by four cases.
The PRF header has tag one and is unclassified. Between refreshes
lf/12 stays constant. Thus the coefficient list equals co. In
chainL the head query is stepL with current X, classified by
cls_step. By queryList_bind and good_all the classified prefix
length is k. Therefore the head is exactly kth at k. Its reply
is w k, giving the displayed recurrence and the tail induction.
At zero remaining steps return the singleton final X. Concatenating
via chainsLs appends precisely that final X to ends. The prefix
length increases by widthL−1, then perLeaf in walkL, perTree in
treeSeq and the layer length in allTrees. These are inductions on
remaining counts with a generalized starting index. They prove
both the claimed prefix lengths and tp k = P k.

First apply the trace proof to the constant zero table with r,w
zero. By ofProgram, d0 is kth on that table, so d0 is independent
of sk. At out-of-range k the classified list length is n and the
default is common. Now install r at request (seed128 sk) and set
w k=y(d0 k). Installation preserves all distinguished words.
On the placed table all_placed gives exactly the classified reply
hypothesis and step_off preserves all PRF replies. Thus the second
application proves grid independence of every true packet and mark.
Later edits preserving PRF and the values at P k preserve this
trace by the same induction, using the head equation before reading
its reply. Mere off-class stability alone would not prove this
last assertion for unclassified PRF reads.

Every X is below 131·2^121. At zero use startOf_lt of
[Top2752Leaves](../../src/Top2752Leaves.lean), which is generic in
co, lf and c. At a successor the low part is below 2^121 and the
residue is at most 130. Thus the expression fits 129 bits. Induct
through the same list constructors for the four-layer shape.

## 3. Upper family

Use all of Bank.book filtered by cls.isSome for the chain part of
U.cells. Add the upper nonchain blocks of the preparation for the
three HT leaf and join kinds, offers 1…3, key merge and the two
repeat stages. Use their disjoint parser images, respecting the
classifier's key priority. Set U.chain to cls.isSome, U.phys to
q=P k at its classified index, U.W=w k there and U.liveLab=X(c,st).
Use the suffix release test of [ReaderServiceRule](ReaderServiceRule2752.md)
for uavail. At a nonchain cell use fixedP exactly on the prescribed
part of its cylinder and W the full fixed reply. A singleton
prescribes its whole block. Default unused fields to zero or false.

For word j write bⱼ for its unsigned value. On classified packets
decode liveOp by

    b₂ + 2^64 b₃ + 2^128 ((b₀ div 2^40) mod 2).

Use the resulting 129-bit value. The first node in both wireF
and wireFold is X. By query_word and nodesPayloadWord, words 2
and 3 carry its low 128 bits. The step is below 128, and all
earlier header fields fit their widths, so there is no carry
into bit 40. [hiMaskOf_bit](../../src/Alias29TreeFold.lean)
at zero gives exactly X's high bit there. Thus liveOp=liveLab
on every physical chain packet, including folded steps. Do not
truncate the low payload to 121 bits. The residue also occupies
bits above 120. The other U cells have low byte 0 or 4, proving
UpShape. All U fields are common over the pair grid.

## 4. Lower families and Deep

Use a common variable type V consisting of a dummy plus tuples
(place, owner, quarter or half site, degree) in the finite ranges
of [PhysicalMenu §3](Uniform2754WorkerThreePhysicalMenu.md). Use
only the selected index at a site and degree as a variable. At
unused tuples and the dummy take val=0, E empty and hid false.

* Q.isQ holds on each actual row-one degree-seven pair at nonce
  0…4 for all operands, including inactive blocks. Q.zeros returns
  its ordered row-two child sites at degree zero. Set Z to the deep
  label there and zavail to membership in the processed closure.
  On active records pnonce means examined, otherwise all five are
  prescribed. W is the corresponding full reply moved from the
  zero-base site. The rebase keeps the nonce and changes the two
  operand slots to Z. At unprescribed cells W may be zero.
* At active places M.kind is unary for the ordinary lower unary
  format and half for a row-zero degree-seven nonce-zero pair.
  Use none elsewhere. Restrict to actual sites. Form cands at
  the requested header by traversing the examined requests, once
  per distinct request, retaining the lifted full answer. A unary
  uses one symbolic next-degree source, a half uses the ordered
  two quarter zeros. Write var for the selected index and fixed
  with its actual label for every other index. Choose selU at the
  next degree when variable, and sel on each side at the selected
  quarter zero. Set val to the selected label, E to the image of
  the other examined indices at that site and degree, and hid to
  absence from the projected grant. Thus VarSel and FixedIn follow
  by membership in the construction. Distinct examined labels give
  ValOut. For UniqueM two matching unary candidates have equal
  sources, hence the same index by distinctness. At a half apply
  this argument on both sides, then use injectivity of the menu
  pair map. Duplicate visits were merged. Other formats have empty
  cands. This proves uniqueness including after any allowed variable
  change, since val still avoids E.
* R.cells is the rest of the owner blocks Bₚ after deleting Q and
  M decoder domains. Use the recorded fixed addresses as Presc
  and their full replies as W, fixing the whole remainder on an
  inactive block. This includes owner tips, joins and layer-zero
  offers. Ring cells here have row 0 or 1, hence the row field
  at offset 90 is at most 1. Other cells have tag 0 or 4.
  This proves RecShape. Upper tag-zero kinds differ from owner
  kinds 5,6. At tag 4 the layer-zero offer is distinct from
  layers 1…3. The ring tag 231 is absent from U. Q and M differ
  by row or degree, and R excludes both. These are the four
  hypotheses of fams4_disj.

Define Δ.siteOK constantly true, so AllSites is immediate. Use
independently prepared labels and representative functions on all
deep locations of [DeepRead §2.2](Uniform2754WorkerThreeDeepRead.md),
including the added sites, with arbitrary defaults off the valid
degrees. Set Δ.U to the projected label and Δ.D to that location's
table of full representatives. At a seed keep the actual seed
reply separately for table placement. Take avail from the processed
lower closure, false at unused sites. Use the annotated specialization
of ReaderServiceRule for sign and grant (empty-coordinate version
with constant false grant and availability recomputed from history
is sufficient). Set Δ.bg=bg and Δ.other=gateOther of the four
families and bg. The latter refers to Q,Z,M and the specialized
availability functions already defined, so there is no recursive
definition of Δ. This supplies GridData including ho and hb.
Use the preparation's common background at candidate seed forms,
the physical selector replies at frames and a common default
outside D. Genuine seed exceptions will be placed separately.

## 5. Original table and fixed point

Build T before the service exchange, column by column. Start with
the normalized assignment on D. Install at the genuine coefficient
addresses and place the chain classes by §1. Keep the entire
result on those classes. Fill the remaining disjoint blocks as
follows, using their already sampled completions.

1. Take the upper nonchain blocks unchanged from the recorded
   assignment including the actual merge and two repeats.
2. At deep locations put the sampled lift at the genuine operands
   and the sampled completion on the complement. For seed locations
   use the genuine operands for this column. Put the full salt
   seed replies at their genuine forms. Keep the indexed coefficient
   installation. The genuine salt and coefficient forms have
   distinct wire domains. Outside the genuine forms use the shared
   background on nondeep candidate forms.
3. Rebase the entire owner assignment at the prepared deep bank
   by the quarter permutations. On other owner cells leave it
   unchanged. At all remaining cells use bg.

No later block alters a chain or indexed PRF reply. In particular
§2 applies to T. Verify Place by cases. At deepAt=some the
nonseed genuine case is the prescribed lift. At a decoded gate
use fams4_disj and the decoder equations. Q.Presc gives precisely
the moved zero-base reply. M.Presc gives a matching candidate,
whose answer agrees with the unique examined request. R.Presc
and U.fixedP read their fixed assignments. U.phys invokes §2.
These cases give TableWord. Off both decoders, any nonbackground
override is a genuine coefficient or salt request, hence Gen by
request_gen or seed_gen. This proves the third conjunct. The
genuine bottom seed is already inside deepAt.

Now take Tf=T. Extensionality and the same cases give

    placeT fams Δ bg sk T = T.

At unprescribed deep and gate cells and at Gen the definition
keeps Tf literally. Everywhere else use the just proved conjunct.
Thus GridData.gate on Tf sees this **physical** table. Defining
Tf by the unswapped y would lose the displaced complement.
The probability statement is separate, requiring the physical
mixture and free law.

## 6. Transcription cost

Estimate 900–1600 Lean lines for restriction, indexed traces,
shape and the fixed-point bridge, plus 700–1400 for concrete
record adapters given the record invariants. This excludes proving
those invariants from the machine. Use four layer cases and symbolic
interval arithmetic, structural induction on sequence lengths,
function extensionality for tables and sum reindexing on finite
subtypes. Keep total, Bank.book and all representatives opaque.
No evaluation over the chain index range or whole table, no new
probability charge.

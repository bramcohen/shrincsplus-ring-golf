# R4 — a finite leaf type and its key fibres

Use [Leaves and Tags](../../src/Uniform2752ReaderPreparation.lean)
for the key type RawTable × Experiment.Seed D in
[preparedReader](../../src/Uniform2752ReaderLogAssembly.lean).
Here is a construction keeping the physical record on the leaf
without needing a conditional sampler on zero-mass keys.
All products and sums until the final probability equality are rational.

## 1. The leaf tree

Write B₀=2^256. Take a uniform layout u in the image of
unpackCoefficients, a uniform ρ in its fibre, a uniform sk and
a padded private tape c with the finite TS weights. Use independent
indices. Store u even though ρ determines it. For every subsequent
block use the following node.

Given the completed prefix h, take its next finite coordinate set
C(h) of still unassigned normalized addresses. A child consists of
a vector v on C(h) and a decoration d of positive conditional
weight δ(h,v,d). Give it outgoing weight

    B₀^(−|C(h)|) δ(h,v,d),     ∑ d δ(h,v,d) = 1.                 (1)

Here is one implementation of the decorations for
[ReaderMixture §2](ReaderMixture2752.md). Use dependent pairs so
a choice of prefix determines the types at the next level.

1. Chain classes use the distinguished normalized slot and ordered
   complement. Read its full word from v. The physical placement
   permutes to the packet determined by the earlier classes. The
   decoration is deterministic.
2. Visit upper blocks in ancestor order, with the chosen or default
   key calls at the cut where their inputs are known. Recover the
   successful projection containing v, or the fixed singleton on
   the remainder. Identify equal projections. A cylinder fixing r
   of m coordinates has B₀^(m−r) extensions, so (1) assigns it
   B₀^(−r) and gives uniform remainders. This uses the disjointness
   of different recovered projections. An alternative for overlapping
   witnesses is the normalization below.
3. In deep order, a prescribed full word w determines the projection
   and the representative at that projection. At every other
   nonempty projection fibre take an independent uniform representative.
   This table is a decoration. For fibre size b the generation in
   projection-first order would assign (b/B₀)(1/b) to w, with the
   same other entries, exactly (1). Use this also at the extra
   locations and retain the genuine seed words.
4. At an owner run the isolated normalized rule on v and record
   its status, examined indices and selected variables. Use the
   entire inactive branch when inactive. At an examined word fill
   unused lift entries as in step 3. Keep choices on a common
   packet only once. For a given active record each prescribed
   label x with b representatives contributes (b/B₀)/b for a
   specified word. The other prescribed and free words each cost
   1/B₀. Conditioning on the status or exclusions reorders this
   law only when multiplied back by their actual masses. Rebase
   positions on the physical side at the already fixed bank.
5. Complete the complement of D's assigned coordinates **inside D**,
   including originals hidden by installation, frame and salt
   placeholders. Draw independent auxiliary data outside this
   assignment, such as high salt parts, by a final empty-coordinate
   node. Leave the selector, actual starts, options and service
   tape for later.

More generally, given an original block kernel k_h(d,v) with
∑ d k_h(d,v)=B₀^(−|C(h)|) for every v, take
δ=B₀^|C(h)| k_h(d,v). This proves (1) and recovers k_h pointwise,
including multiple witnesses. It also states the exact local
identity needed if a proposed record rule is changed. Sequential
blocks with shared random choices must store those choices in h or
be grouped for this check. Uniformity after forgetting the whole
prefix is insufficient.

Pad completed branches with trivial nodes to the common finite
depth, or recurse over the finite ordered list of classes. Take Z
to be the dependent sum of positive choices from root to leaf.
The product p of the edge weights is positive on Z. The projection
key z is (ρ,(sk,y)), with y assembled from the disjoint restrictions
v. Keep the remaining fields on z. They are needed by the service.

## 2. Proof of rep

Fix a complete normalized assignment y. At a prefix h consistent
with y let R be the remaining addresses. Prove by backward induction
that the total outgoing path weight giving y on R is B₀^(−|R|).
At a terminal R is empty. At an internal node exactly one vector
v=y restricted to C(h) survives. Each child has residual size
|R|−|C(h)|, even when the later order depends on d. The sum is

    B₀^(−|C(h)|) (∑ d δ(h,v,d)) B₀^(−(|R|−|C(h)|))
      = B₀^(−|R|).

Formally use Fintype.sum_sigma at a node, sum_eq_single for v and
factor the common child mass. A prior mismatch contributes zero.
Now sum out c by TS normalization. At fixed (ρ,sk,y) the unique
layout is unpackCoefficients ρ. Writing L for the layout count
and nρ for its fibre size, the filtered leaf mass is

    1 / (L nρ |SecretKey| B₀^|D|).

Both layout factors are positive since ρ itself witnesses membership.
The same value after cast is the point probability from expanding
[avgKeys and nu](../../src/Uniform2752MaskAverage.lean) and
[original](../../src/Alias29ColumnReseed.lean). Each pure pair
selects one matching argument and tableDraw has B₀^|D| equally
weighted assignments. This proves Leaves.Represents. The argument
sums over decorations at every step. It never assumes that the
record is independent of the source key.

## 3. The other fields

Set live k to usable(F k) and 0<mass k. This gives live_pos, hu
and full by projections and pairing. For a leaf over a live key
form the quiet input with other false and the physical carry, using
the strong decoder on strong keys and the wide decoder otherwise.
Form s_z by pushing the selector draw SF of that decoder to its
finite support, summing masses at coincident outcomes. A product
table of conditional answer fibres has total one by the finite
product-of-sums identity. Use a fixed default at an empty option
fibre. This is the selector only, before the option table H.

Take T.B = Σ z over live leaves, support(s_z). Put w(z,i)=p(z)s_z(i)
and tagKey(z,i)=key z. Positivity and tag_live follow directly.
At a live k commute the filter on tagKey through the dependent
sum. The surviving leaves are exactly all z with key z=k since
k is live. The inner sum is p(z) times one, proving tag_mass.
An empty live subset is allowed. The none case is handled by
Tags.xi. Tags.rect then shows that reweighting by the conditional
coins restores each tag's original mass. Thus this can be the
same pre-selector law used for R8, with no extra µG. The physical
PM, CM and FF checks and service correctness remain separate from
this source marginal.

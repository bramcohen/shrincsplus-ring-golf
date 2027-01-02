# Exact criterion for the installed HT cutoff supply

The outstanding `CERT.3.2.7.0.u6` application of
`SignLogCapMomentHTFrameBudgetLayout2752.ht_clock_of_supplied_joins`
needs `FrameCutoffSupply l M sh rho j T`. This note identifies the exact
extra condition on a completed residue tree. It is an implication about
fixed data, before averaging over answers.

At every join of `sh`, write its residue tape as `rho_j : Tape C_j
(Fin (max 1 m_j))`, where `m_j = modulus l j`, and write
`s_j = reach rho_j T_j`. Assume the two installed child catalogues have
at least `C_j` records and that their first `C_j` records, projected by
`shadeFin m_j`, equal `left rho_j` and `right rho_j`. Also assume
`0 < m_j ≤ 512`. Make these assumptions recursively at every join,
using the actual child frame numbers. Call this **prefix agreement**.

Define `IdealSupply sh rho T` recursively. It is true at a leaf. At a
join with children `a,b`, tape `rho_j`, and budget `T`, it requires

```text
T ≤ (disc same (left rho_j) (right rho_j) (2*C_j)).length,
IdealSupply a rho_left  ((reach rho_j T + 1)/2),
IdealSupply b rho_right (reach rho_j T / 2).
```

Under prefix agreement at all joins, the exact statement is

```text
FrameCutoffSupply l M sh rho j T ↔ IdealSupply sh rho T.
```

There is a reusable pure-tree supplier. Define `OldSquareGood sh rho`
to be true at a leaf. At a join `.join m C N a b`, require that the
full residue square has at least `N` discoveries and require
`OldSquareGood` of both children. Then the Lean statement to transcribe
is

```lean
theorem idealSupply_of_oldSquareGood
    {sh : Shape} (valid : sh.valid = true) (rho : ResTree sh)
    (good : OldSquareGood sh rho) {T : ℕ} (small : T ≤ sh.out) :
    IdealSupply sh rho T
```

Induct on `sh`. At a join, `sh.out = N`, so the node's full-square
count is at least `N ≥ T`. The stop bound gives `s = reach rho_j T ≤
2*C`; therefore `(s+1)/2 ≤ C` and `s/2 ≤ C`. Shape validity gives
`a.out = b.out = C`, so both child demands meet the induction
hypothesis. The leaf case is immediate. This theorem depends only on
the shape and residue tree, with no catalogue or physical execution.

For the forward direction, take a join. `reach rho_j T ≤ 2*C_j` by
`stop_bound`. `catalogue_disc_length` identifies the installed discovery
count at this cutoff with the residue discovery count there. The first
field of `FrameCutoffSupply` therefore says that the residue count at
`s_j` is at least `T`. Discovery counts are monotone in the cutoff by
`disc_prefix`, so the count at `2*C_j` is also at least `T`. Apply the
induction hypothesis to the two child fields.

For the reverse direction, the full-square inequality and
`reach_supplies` give `T` discoveries by the cutoff `s_j`. Prefix
agreement and `catalogue_disc_length` transfer that inequality to
`((line l M j).past s_j).length`. Apply the induction hypothesis to
the two child fields. This is exactly the conjunction in
`FrameCutoffSupply`. The leaf case is immediate in both directions.

The full-square condition cannot be dropped. Take a single join with
`C=1`, modulus `m=2`, left tape `[0]`, right tape `[1]`, and demand
`T=1`. Equality of residues never occurs, so the discovery count at
`2*C=2` is zero. The stopping clock reaches the end and the cutoff
does not supply one match. The child catalogue lists can match these
tapes exactly, yet `FrameCutoffSupply` is false. This is a counterexample
to deriving supply from prefix agreement alone.

Even successful evaluation at the enlarged width does not repair this
inference. Let the installed left and right child lists be `[0,1]` and
`[1,0]`, with old width `C=1`. Their first old entries still make no
match in the first two half-steps. The enlarged `stopStep` is four,
and the third half-step discovers `(1,1)`. Thus a join with old output
capacity one can fill that capacity and avoid its local `oldShort`
condition while its old square still has zero discoveries. This uses
the actual alternating `newp` order in `Alias29PortDisc.lean` and the
`TreeModel.joinNode` definitions of `evalSlot` and `oldShort` in
`SignLogCapNondraw2752.lean`. The global good event must supply old
square information or a separate comparison argument; a successful
enlarged output is insufficient.

For the installed HT model, the missing theorem must therefore show
`IdealSupply` for the completed slot words on the relevant good event,
at the recursively assigned budgets. `upperCompleted_catalogue` gives
the root order prefix, and `installed_model_word_at` identifies slot
blocks, but neither states this all-frame discovery condition. Once it
is supplied, `catalogue_side_projection`,
`catalogue_reach_supplies`, and `ht_clock_of_supplied_joins` assemble
the physical catalogue clock without a further probabilistic step.

## Route through the existing shortage certificate

The green base has `TreeModel.joinNode_fixed_short`, but it does **not**
yet have `joinNode_fixed_short_of_old_square`. The latter is a needed
lemma: a deficiency in the old child square at a charged internal node
implies the corresponding `joinNodeFixedSite.short` event. Its
hypothesis uses the full old square, even if enlarged `evalSlot` later
fills the output. It is therefore the relevant certificate for the
example above; the local `TreeModel.oldShort` field is weaker at this
point.

Its exact conclusion, with `m = (widths k).get d.succ` and the same
`left`, `right`, `emb`, `hL`, `hR`, and `hagree` parameters as
`joinNode_fixed_short`, is:

```lean
(hlt : (disc agree xs ys (2 * m)).length <
    (widths k).get d.castSucc) :
  (joinNodeFixedSite k d left right newCap hL_old hR_old emb).short
    (fun t => lowBits 120 (ω t))
```

From successful child evaluation, `slot_spec` gives at least `m`
entries in `xs` and `ys`. Their first `m` entries equal the decoded
old output slots by `slot_entry`. The existing
`disc_length_eq_cntS` equality therefore identifies this old-square
discovery count with `cntS` of the two fixed-site slot blocks. Rewrite
`hlt` by that equality and unfold `Fixed.short` and
`joinNodeFixedSite`; this is the target. Unlike
`joinNode_fixed_short`, no enlarged `stopStep`, `List.take`, or output
`evalSlot` case analysis is needed. The result is valid even when
the enlarged join succeeds.

Here is a conditional induction that avoids replacing the old-square
test by enlarged success. At the root, take the initial demand `T₁`
no larger than the number of offers guaranteed by `Root.Good`.
`Root.Good` gives at least that many discoveries in the old root
square. At a charged internal frame `j`, assume both children evaluated
to lists and the frame's fixed-site shortage event is absent. Also
assume its recursively assigned demand satisfies `Tⱼ ≤ oldCapⱼ`.
If the old square had fewer than `Tⱼ` discoveries, it would have fewer
than `oldCapⱼ`, so `joinNode_fixed_short_of_old_square` would give the
excluded shortage. Hence the old square supplies `Tⱼ`. The clock
bound `reach rho_j Tⱼ ≤ 2*C_j` makes both child demands at most `C_j`.
When `C_j` is the child old capacity, the same argument can continue
down the tree. The uncharged `square` nodes compare every pair, and
their `n ≤ C_j*C_j` construction bound supplies their old square once
both child lists have length at least `C_j`. Leaves require no
discovery condition.

The Lean supplier still needs to identify each model join with the
appropriate fixed site and prove that its completed words use the same
embedded answer slots as that site's shortage certificate. It also
needs a derivation of successful child evaluation and the initial
root demand bound.
These are separate from the deterministic cutoff equivalence above.

For the **concrete installed tree**, successful child evaluation can
be derived from root goodness rather than supplied independently.
`RootModel.rootSlot` is `rootFromRaw` of `rawSlot`. If `rawSlot` were
`none`, both root lists would be empty and `Root.Good` would require
the positive offer count to be at most zero. Hence root goodness
forces `rawSlot = some (L,R)`, which in turn forces both root child
`evalSlot` calls to return `some`. At every `TreeModel.joinNode`,
the definition of `evalSlot` returns `some` only after both child
`evalSlot` calls returned `some`; `square` and `charged` build exactly
these join nodes, while `upgrade` changes only the fit proof. Induct
down the installed construction. This implication is specific to
the installed combinators and is not a field of an arbitrary
`TreeModel`. It removes the separate success assumption in the
conditional shortage route once `Root.Good` is established.

`UpperModel.Kit` is a structure with an opaque `build` function, not
an inductive syntax tree. Thus the last induction must follow the
definitions of `single`, `double`, `square`, `charged`, `upgrade`, and
the concrete `htZero`/`htOne`/`htTwo` expressions. A reusable
companion certificate can pair each `Kit` with its tree shape, the
recursive site-slot injection, and the assertion that success of
its `build` output entails success of the installed child models.
The `pair` constructor composes two certificates by inspecting the
two child `evalSlot` matches; `upgrade` passes the certificate
through unchanged. Proving a generic statement for arbitrary
`Kit` from its current four fields is too strong: those fields do
not record its internal child decomposition.

For the catalogue side, a physical-success route is already partly
installed. `RootModel.good_descendants` in
`SignLogCapDescendant2752` gives successful `evalPhys` lists for the
two root children. `TreeModel.joinNode_evalPhys_eq_some` (used by
`join_part`) recovers the two child `evalPhys` lists from a successful
join. Repeating this down the concrete `Kit` construction supplies
every frame list needed by the `AtTree`/`Part` catalogue induction.
Only after those physical list identities are established must they
be transferred to the completed slot words, through the global
fresh-schedule equality described below. This avoids assuming
successful slot evaluation as an independent premise in the
catalogue construction.

## Root square from `Root.Good`

The root is a separate first case of this induction. In
`SignLogOrders2752.lean`, `Root.Good i` explicitly includes
`offers i.val ≤ (x.draws (oldWidth i.val)).length`, and `draws m`
is the packed discovery list at exactly `2*m` half-steps. Packing
does not change length. Thus every initial demand
`T ≤ offers i.val` is supplied by the root old square.

For the installed `RootModel.rootFromRaw`, the two lists in this
square are stopped prefixes of the successful child lists. The
`good_no_twins` theorem supplies success and child lengths at least
`oldWidth i.val`. Consequently `stopStep` is at least twice that old
width, so each stopped prefix retains the first old-width entries.
`Root.square` then identifies all old-square discoveries on these
stopped lists with those on the underlying child lists. This is the
precise root bridge needed before descending to the fixed-site
shortage certificates. It uses only the bound on the initial demand;
it does not assert that an arbitrary larger demand is supplied.

A standalone form of that bridge, in the namespace containing
`rootFromRaw`, is:

```lean
theorem rootFromRaw_old_square (i : Fin 4) (L R : List Label) (m : ℕ)
    (hL : m ≤ L.length) (hR : m ≤ R.length) :
    disc (rootAgree i) (rootFromRaw i (some (L,R))).left
      (rootFromRaw i (some (L,R))).right (2*m) =
      disc (rootAgree i) L R (2*m)
```

Write `s = stopStep L R`. Its defining minimum and `hL,hR` give
`2*m ≤ s`, hence `m ≤ (s+1)/2` and `m ≤ s/2`. Taking `m` entries
of the two stopped lists therefore gives `L.take m` and `R.take m`.
Apply `Root.square` once to the stopped `Root` and once to the
unstopped `Root` with lists `L,R`; the common old prefixes identify
the two discovery lists. No label decoder or catalogue argument is
needed for this local equality.

The local lemma can be transcribed in the namespace of
`SignLogOrders2752.lean` as follows:

```lean
theorem root_old_square_supply (x : Root) (i : Fin 4)
    (good : x.Good i) {T : ℕ} (small : T ≤ (data i.val).offers) :
    T ≤ (disc x.agree x.left x.right (2 * oldWidth i.val)).length := by
  have count : (data i.val).offers ≤
      (disc x.agree x.left x.right (2 * oldWidth i.val)).length := by
    simpa only [Root.draws, List.length_map] using good.2.2
  exact small.trans count
```

This statement is about the stopped `Root` lists. Applying it to the
underlying child lists additionally uses the prefix argument above.

The resulting slot-model theorem can be stated without a separate
initial demand. In the namespace `RootModel`, for `M : RootModel Q V i`:

```lean
theorem rootSlot_good_old_square (ω : Fin M.T → Ans)
    (good : (M.rootSlot ω).Good i) :
    ∃ xs ys,
      M.left.evalSlot (ω ∘ M.eL) = some xs ∧
      M.right.evalSlot (ω ∘ M.eR) = some ys ∧
      (data i.val).offers ≤
        (disc (rootAgree i) (xs.map M.toLabel)
          (ys.map M.toLabel) (2 * oldWidth i.val)).length
```

`rootSlot_good_children` supplies `xs,ys` and their evaluation
equalities. Each child's `slot_spec` gives length at least its
`oldCap`, and `M.left_old`/`M.right_old` identify that with
`oldWidth i.val`. Mapping by `M.toLabel` preserves length, so
`rootFromRaw_old_square` identifies the stopped-root old discovery
list with the discovery list of the full mapped child outputs.
Finally `good.2.2` bounds `offers` by the length of the stopped-root
`draws`; `Root.draws` is exactly `disc.map pack`, whose length is the
discovery length. Any `T ≤ offers` then follows by transitivity.
This proves the root old-square supplier on completed slot words;
the child catalogue and site identities still need their own bridges.

## Rank-to-residue bridge at one child

The needed prefix agreement has a short local proof once the model
output list is identified with the catalogue child list. Let a child
`TreeModel` evaluate the completed slot words `ω` to `some xs`, and
let `C ≤ xs.length` be its old width. For every `r < C`, its
`slot_entry` equation is

```text
xs[r] = outDec (ω (outSlot r)).
```

If `outDec = labelDec`, `labelDec_shadeFin` turns this into

```text
shadeFin m xs[r] = resMod m (ω (outSlot r)).
```

For a short-decoded tip the parent modulus is one, so both residues
are the unique element of `Fin 1` without needing decoder equality.
List extensionality then identifies the projected `take C` output
with the tape formed from these output slots. Apply this separately
to left and right children. The remaining global step is to show
that the structured `AnsTree` coordinates at the join are these same
ranked `outSlot` answers and that `Catalog` uses the resulting `xs`
and `ys` as its child lists. `installed_model_word_at` gives numerical
slot coverage but does not by itself prove those dynamic identities.

## The required site-to-slot injection

`TreeSite` places the current join's two `Fin C` blocks before its
recursive child sites. The installed `TreeModel.joinNode` schedules
the two whole child models first and its own output block last:
`T = left.T + right.T + newCap`. Thus a flat numerical identification
between a `TreeSite` coordinate and an installed slot index is false
at a nested join. The block permutation in
`installed_model_blocks_perm` proves counts and labels of blocks, not
the answer value at a coordinate.

For example, let a width-one left child itself join two width-one
tips. Its physical slots are tip-left at `0`, tip-right at `1`, and
its output at `2`. At the parent, the first left-rank site is that
child output, hence physical slot `2`, while the child's two
descendant sites account for physical slots `0` and `1`. This already
rules out a preorder, identity-on-index site map.

The needed map is recursive. Assume the join shape has child width
`C`, the corresponding child models have `oldCap = C`, and each
child's `outSlot : Fin newCap ↪ Fin T` is installed. Write `eL` and
`eR` for the two child embeddings into the parent slot domain, as in
`TreeModel.joinNode`. Map the current site's left rank `r : Fin C`
to `eL (left.outSlot r)` and its right rank to
`eR (right.outSlot r)`, using `C ≤ newCap` to cast `r`. Map every site
inside the left or right subtree by composing its recursive map with
`eL` or `eR`. The root output block is separate: rank `r` maps to
`embAddRight (left.T + right.T) newCap r`.

This map is injective by disjoint child slot ranges and, within each
child, separation of that child's output block from its descendant
site slots. At a `doubleTip`, the extra first-query scratch slot is
outside `TreeSite`; it needs the separate `LeafScratchSite` summand
already counted in `SignLogCapMomentCoupling2752.lean`. Enlarged
output ranks beyond old `C` also stay outside the old `TreeSite` map.
The `slot_entry` and `labelDec_shadeFin` bridge above applies to this
injection. An equality between `modelWordAt` and frame/rank metadata
can then be proved by structural induction over the installed model,
including the HT1 ragged branch. Cardinality and block permutation
alone cannot replace that induction.

The induction must carry **two embeddings and a disjointness
invariant**, rather than just injectivity of the site map. At a node,
carry `siteSlot : TreeSite sh ↪ Fin M.T` and the installed
`M.outSlot : Fin M.newCap ↪ Fin M.T`, with disjoint ranges. The leaf
case has empty `TreeSite`, so separation is immediate, even for a
double tip with its separate scratch slot. At a join, the left and
right old-rank site images use `left.outSlot` and `right.outSlot`,
while descendant site images use the recursive `siteSlot`. The child
disjointness invariant separates those two kinds of coordinates.
`eL` and `eR` separate the children, and `eS` separates the new
parent output from both. This proves injectivity and the new
site/output disjointness in the same structural step. Omitting that
stronger invariant leaves the within-child collision case open.

One minimal Lean interface for that invariant, after opening
`Uniform2752.Trees` and the `TreeModel` and `TreeSite` namespaces, is:

```lean
structure SiteSlotBridge {Q V : Type} (sh : Shape) (M : TreeModel Q V) where
  siteSlot : TreeSite sh ↪ Fin M.T
  oldCap_eq : M.oldCap = sh.out
  disjoint_out : Disjoint (Set.range siteSlot) (Set.range M.outSlot)
```

The installed-model proof would construct this structure together
with the frame/rank equation for `siteSlot`. The three fields alone
establish the recursive slot geometry; they do not identify the
catalogue lists or prove `FrameCutoffSupply`.

The join injection has an explicit four-case definition. Let
`uL : Fin C ↪ Fin left.newCap` and
`uR : Fin C ↪ Fin right.newCap` be the old-rank inclusions, using
`left.oldCap = right.oldCap = C` and `old_le_new`. With child bridges
`sL`, `sR`, set

```text
siteSlot(inl (inl r)) = eL (left.outSlot (uL r)),
siteSlot(inl (inr r)) = eR (right.outSlot (uR r)),
siteSlot(inr (inl x)) = eL (sL x),
siteSlot(inr (inr y)) = eR (sR y).
```

Within one child, a rank site cannot collide with a descendant site
by that child's `disjoint_out`; the two rank maps and two descendant
maps are injective. Across children, `eL` and `eR` have disjoint
ranges. All four images lie in the left or right prefix of the
parent's slot domain, whereas `M.outSlot = eS` lies in its final
output block. These cases prove both injection and the next
`disjoint_out` invariant. At a tip the source `TreeSite` is empty,
so neither the ordinary output slots nor the extra HT1 scratch
slots enter the map until the parent takes old-rank output slots.

At the installed `RootModel`, there is no new `joinNode` output block
inside `M.T`: its domain is `left.T + right.T`. Apply the same
left/right construction to the root shape's `TreeSite` coordinates,
using `M.eL` and `M.eR`. The separate `Fin O` summand of
`TreeSite sh ⊕ Fin O` represents the offer answers in the HT coupling;
it must not be assigned a child-model slot. This matches
`installedModelWordBlocks`, which contains the two model subtrees but
omits root offers. The root `Good` argument above uses these offer
answers only after the model has formed its root order.

## Projection for the HT coupling

The site injection also gives a fixed uniform projection for the
generic `ht_cylinder_couple_projected_le` interface. Let `M` be the
installed root model, let `O` be its offer count, and take the full
ordinal answer index type to include `Fin M.T ⊕ Fin O`. Given the root
site injection `e : TreeSite sh ↪ Fin M.T`, define

```text
project(ω)(inl site) = ω(inl (e site)),
project(ω)(inr offer) = ω(inr offer).
```

The induced index map from `TreeSite sh ⊕ Fin O` into
`Fin M.T ⊕ Fin O` is injective. A uniform function on the larger
finite index type therefore restricts to a uniform function on the
smaller one: each projected assignment has exactly
`|Ans|^(|I|-|TreeSite sh ⊕ Fin O|)` preimages. This proves the
`uniform` hypothesis of the projected coupling theorem without
asserting that the two index types have the same cardinality. The
unused coordinates include enlarged output slots and HT1 tip
scratch. The physical `stepReq` still must issue the installed
model's causal queries in their actual order and connect those
ordinal answers to the completed hash. The projection formula alone
does not prove that dynamic coupling.

For transcription, the reusable finite-product lemma has this exact
mathematical statement for the project answer type `Ans`:

```lean
theorem expect_restrict_embedding {I J : Type} [Fintype I] [Fintype J]
    (e : J ↪ I) (F : (J → Ans) → ℝ) :
    (𝔼 ω : I → Ans, F (ω ∘ e)) = (𝔼 η : J → Ans, F η)
```

Split `I` into the image of `e` and its complement. Reindex the
uniform function space by the resulting equivalence
`(I → Ans) ≃ (J → Ans) × (complement → Ans)`, then apply the
project's `ex_equiv` and `ex_fst` lemmas. No independence assertion
about the physical query addresses is used in this finite-product
calculation; that assertion belongs in the ordinal coupling.

## Preserve model outputs through catalogue stitching

`SignLogUpperBandMixed2752.model_lists` currently returns a `Catalog`
and the root order prefix, but its conclusion does not name each
installed model subtree's output list at frame `j`. The proof path
already constructs those lists. In `SignLogUpperNodes2752`, a
`Part l I h j ys` contains a table with `M j = ys`.

The first exact, local strengthening is at the root. In
`SignLogUpperRootLists2752`, with the same inputs as `root_lists`,
one can prove:

```lean
theorem root_lists_with_children [DecidableEq Q]
    (T : RootModel Q Label k) (z : Q → Ans)
    (mod : LogHeap.modulus l 1 = rowMod k.val)
    (idLabel : ∀ x, T.toLabel x = x)
    (left : AtTree l I h z 2 T.left)
    (right : AtTree l I h z 3 T.right)
    (good : (T.rootOf z).Good k) (safe : ¬ T.ovfOf z) :
    ∃ L R M,
      T.left.evalPhys z = some L ∧
      T.right.evalPhys z = some R ∧
      M 2 = L ∧ M 3 = R ∧ Catalog l I h M ∧
      (T.rootOf z).order k <+: (line l M 1).allPairs.map pack
```

The current `root_lists` proof already obtains `L,R,hl,hr` from
`T.good_descendants`, then `M,ml,mr,all` from
`parts_root (left L hl) (right R hr)`. Retain `hl,hr,ml,mr` in the
output tuple. The existing `catalog_of_nodes` and order-prefix
arguments supply the final two conjuncts unchanged. This theorem
does not assert identities at every descendant; that requires a
stronger `AtTree`/`Part` invariant. It does establish the two root
child catalogue identities needed for the initial old-square bridge.

`Part.tip` sets this equality directly. `Part.join` builds
`stitch j ys L R`: its value at `j` is `ys`, while
`stitch_left` and `stitch_right` preserve every descendant value
from the corresponding child tables. Finally `parts_root` stitches
the two root-child parts, preserving frame `2` and frame `3` and
every descendant value. Therefore a structural induction alongside
`Models` can return one `M` and, for every installed frame, the
equation `M j = ys_j`, where `ys_j` is that frame model's successful
`evalPhys` list. The current existential `model_lists` statement
forgets these equations, but its construction does not obstruct
them.

The next local lemma can retain the immediate children without yet
changing `AtTree`. With the same premises as `Part.join`, prove

```lean
theorem Part.join_with_children (pos : 1 ≤ j)
    (node : Node l I h j ys left right)
    (A : Part l I h (2*j) left)
    (B : Part l I h (2*j+1) right) :
    ∃ M : ℕ → List Label,
      M j = ys ∧ M (2*j) = left ∧ M (2*j+1) = right ∧
      ∀ a, UpPath a j → a < count l → AtNode l I h M a
```

Destruct `A` and `B` into tables `L,R` and root equations. Take
`M = stitch j ys L R`. The present `Part.join` proof already shows
`M j = ys` and the `AtNode` field. For `M (2*j) = left`, apply
`stitch_left pos (UpPath.self _)` then the left root equation;
similarly use `stitch_right` for `2*j+1`. This local theorem exposes
the two immediate frame identities, but a *single* global catalogue
table with identities at all descendants still requires carrying
those identities through recursive `stitch` calls.

For the completed hash, `RootModel.rawPhys_packet_complete` gives
the root-child `evalSlot` lists as physical lists. A descendant
version must restrict the root's fresh schedule to that subtree's
slot embedding and use its `TreeModel.coupled_eq`, as in the proof of
`TreeModel.evalPhys_complete`. It is not enough to apply
`evalPhys_complete` directly, since the global completed hash is
defined from the root schedule rather than from a separately
completed subtree schedule. Combining the descendant equations with
the strengthened catalogue stitching gives the output-list identity
for the rank-to-residue bridge. It still requires successful
evaluation at each subtree and the explicit `TreeSite` slot map
above.

## Price the old-square failure directly

There is a cleaner probabilistic interface than trying to recover an
old-square fact from the installed `oldShort` predicate. The example at
the start of this note proves that implication false. Define a new
predicate, recursively on the *installed* model construction, whose
local charged clause is:

```text
SquareBad(j, ω) := there are successful child lists xs, ys at frame j
  and (disc agree_j xs ys (2 * oldChildWidth_j)).length < oldCap_j.
```

The recursive predicate is the disjunction of this local clause and
the corresponding predicates on the two children, with each child
answer array restricted through its actual `eL` or `eR` slot
embedding. A tip has `False`. A full modulus-one square has only its
two recursive clauses: whenever both children succeed, its full
old square has `C*C` discoveries and its output cap is at most
`C*C`. In the concrete HT construction the full squares occur at the
uncharged bottoms and their descendants have no charged sites, so
their square-failure predicate is `False`.

At a charged join, apply
`TreeModel.joinNode_fixed_short_of_old_square` to the local clause.
It gives `joinNodeFixedSite.short` at the *same* node, even when the
node's enlarged `evalSlot` returns enough answers and `oldShort` is
false. Apply the child induction hypotheses to the other two clauses.
This is exactly the implication required by `Cover.node`, with the
same singleton-at-depth plus left-list plus right-list site accounting
as `tracked_join`. `Cover.empty` handles each bottom full subtree.
At the root, add a local clause for fewer than `offers` discoveries
in the old root square of successful child lists, as well as the two
child square-failure predicates. The root clause gives the top
`Fixed.short` by the same `disc_length_eq_cntS` calculation in
`root_upper`; use its `top` fixed site and `Cover.node` to combine
the child covers at depth one. `Cover.upper` then gives an `Upper`
bound for this new root predicate. `Root.Good` separately excludes
its local clause.

The installed `RootModel.rootOldShortSlot` already has exactly this
local root old-square clause as its first disjunct. In
`SignLogUpperRoot2752.root_upper`, the first branch of `Cover.node`
turns that clause into `top.short` using `disc_length_eq_cntS`;
the other branches are the two child `oldShort` events. Thus the
new root construction needs no different top fixed site or root
counting proof. Its change is to replace each child `oldShort`
cover by the combined child `oldShort ∨ SquareBad` cover, preserving
the same `Cover.node top` and a single `Cover.upper` charge.

For the final budget, strengthen this to **one combined event**. At a
charged node let `ExtendedBad` be the disjunction of its installed
`oldShort` predicate and `SquareBad`, including the corresponding
combined child events. The two local clauses imply shortage at the
same `joinNodeFixedSite`: `joinNode_fixed_short` handles local
enlarged-output deficiency, and
`joinNode_fixed_short_of_old_square` handles old-square deficiency.
The existing `tracked_join` proof and the square proof therefore use
the same `Cover.node` witness and the same left/right list positions.
At the root take `rootOldShortSlot ∨ SquareBadRoot`; both local root
clauses use the `top` fixed site of `root_upper`. A single
`Cover.upper` proof prices their union with the original `Upper`
allowance. Charging `SquareBad` by a second independent `Upper.bound`
would double that allowance and might not fit the certificate budget.
The combined event also projects to the old `rootOldShortSlot` event,
so any existing use of its upper estimate can use the stronger
estimate without a second charge.

Merely unpacking the old theorem `Upper k M.rootOldShortSlot` cannot
price the counterexample: its event excludes old-square failures
with enough enlarged output. The combined construction retains the
actual node-to-site association and may reuse `Cover` without
changing its statements.

A minimal implementation should add a **companion certificate** to
each concrete `UpperModel.Kit.build`, leaving `Fits` and its existing
`Tracked` field intact. For a built tree `M` at charged depth `n`, the
companion carries a predicate `squareBad : (Fin M.T → Ans) → Prop`
and the stronger cover

```lean
∀ {T : ℕ} (e : Fin M.T ↪ Fin T),
  Cover k T n (fun ω => M.oldShort (ω ∘ e) ∨ squareBad (ω ∘ e))
```

It also records the deterministic implication that, when a join's
children evaluate successfully and `squareBad` is absent, the full
old square has at least that join's old output capacity. At `single`
and `double`, `squareBad` is false and `Cover.empty` applies. At
`square`, its children are `full` kits with false square-failure
predicates, and successful children plus `n ≤ c*c` make the
modulus-one old square sufficient; its predicate remains false.
`upgrade` changes
the shape bound but keeps the same built tree, so it transports the
companion unchanged. At `charged`/`fixedStep`, the local old-square
clause uses the new `joinNode_fixed_short_of_old_square`, the local
`oldShort` clause uses `joinNode_fixed_short`, and recursive clauses
use child companions. All local clauses point to the same
`joinNodeFixedSite`; `Cover.node` combines them without adding a
second fixed site. This induction follows the actual `htZero`,
`htOne` (including its ragged right branch), and `htTwo` expressions,
which is necessary because `Kit.build` is opaque as a structure
field.

On the complement of `SquareBad`, root goodness first gives
successful evaluation at every installed node. The absence of the
local charged clause then gives at least `oldCap_j` discoveries in
each charged old square. The modulus-one product bound gives the same
at full joins. The root good event supplies its offer demand. Since
all recursive demands are at most the relevant old output caps, the
pure `idealSupply_of_oldSquareGood` induction above yields
`IdealSupply`. Catalogue prefix agreement and the site-to-slot bridge
then turn it into `FrameCutoffSupply`.

This route still requires the global projected event for the new
`Upper` witness to use the completed root slot answers, and it
requires the catalogue identities described above. A bare
`Upper` probability inequality does not supply either deterministic
identity.

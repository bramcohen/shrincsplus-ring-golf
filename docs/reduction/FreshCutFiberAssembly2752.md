# Full fresh price on live cut classes

RL-02 supplies the `ht2` field of `StageLaws sheet15Flow`.
The relevant source snapshot is bundle-0101e at
`9cbdea0b8ded9daf6e6b31b4e9de55f9f9619f5c`.
Use the finite class `K D` of `SignLogCapMomentCutClass2752`.
Its `kap` records cut time, signing view, keygen view and seed answer.

## Statement and remaining inputs

Fix a key, message, keygen oracle computation and the two keyed views
`tree := keyedView tree0 top` and `mark := keyedView mark0 top` on
`Sample D`. Use the trace
`t := msgTrace sub sk tree mark m (sheetInner sheet15Flow fee live)`,
where `fee k g := feeAt sub sk tree mark k (m,g)` and
`live k g := liveAt sub sk tree mark k (m,g)`. Fix `i` and `j`.
Take `τ := kap sk top m tree0 mark0 i`. Use `q0C`, `b0C`, `markC`
and `fsC` for the four class functions at this same cut.
The `q0C` argument `hD` supplies coverage of the scan coordinate.

Write `LiveClass c := ∃ g, τ g = c ∧ t.live i g = some j`. The existing
`fresh_of_fibers` proof consumes the following weaker `hinv` at its
existing location. All other binders in that theorem keep their types.

```lean
(hinv : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
  ∀ h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
```

Use `cut_hinv` here with two physical inputs. The scan coordinate is
unread by the signer at the cut on tables live at `j`, and unread by
`top` on all the tables at this cut. A live class gives both directions
of the update equivalence, including for a queried table initially
outside the class.

The remaining local price input has the following exact Lean type in
this notation, with `q₀ := q0C ... i`, `b₀ := b0C ... i`,
`mk := markC ... i`, `fs := fsC ... i` and
`widthOf g := widthAt sub sk tree mark i (m,g)`.

```lean
(hfresh_w : ∀ c (w : Width),
    (∃ g, τ g = c ∧ t.live i g = some j) →
    (𝔼 g : D → BitVec 256, if τ g = c then
      (if t.live i g = some j ∧ t.kind i g = .fresh ∧ widthOf g = w
       then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
    (blockRate BUDGET_SIGN ^ b₀ c * (rate15 : ℝ) *
      (freshSlope j * zWidth w + freshOffset j)) *
      (𝔼 g : D → BitVec 256, if τ g = c ∧
        Uniform2752.PhysSelect.kind (mk c) (fs c) (g (q₀ c)) = .fresh w
        then (1 : ℝ) else 0))
```

The result `fresh_sheet15_of_cut_classes` is exactly

```lean
part sheet15Flow t i j .fresh ≤
  sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j
```

## Proof

Partition the fresh quote and the incoming weight by `τ`. On a class
with no live witness, both contributions vanish. On a live class,
`cut_hconst` makes `t.live i g = some j` constant. The second
projection of `cut_hlive` identifies the incoming fee as `b₀ c`.
Thus the class weight is exactly its mass times `R ^ b₀ c`.

On this live class, split the fresh quote by the unique selected width.
For each width apply `hfresh_w`. Apply `fiber_fresh_le` using
`cut_hinv` at the same class and its live witness. The result bounds
the selector probability by class mass times
`acceptance * strict2752.wt (widthIndex w)`.
Multiplication preserves the inequality by `freshAff_nonneg` and
nonnegativity of `R ^ b₀ c * rate15`.
The width law `widthRho_sum` turns the weighted sum of the affine price
into `freshSlope j` times the mean of `zWidth`, plus `freshOffset j`.
After summing classes, `sheet15Flow_hinner` gives the displayed bound.

This is the existing paper proof underlying `fresh_of_fibers`. The one
use of `hinv` is already inside the branch that introduces the live
witness `hne`, so passing that term proves the weaker version.
`stageLaws_of_sheet` supplies its original stronger hypothesis as
`fun c _ => hinv i j c`; its own public statement is preserved.
The installed adapter supplies `cut_hconst`, `(cut_hlive ...).2`,
`cut_hinv` and the sheet constants to the weakened theorem.

## Stage-law interface

The signature of `hfresh_w_of_stages` is already generic in the
outer class map `τ`. To supply the displayed `hfresh_w`, use it with
`τ := kap ... i`, and the ordinary concrete `τHT2`, `τHT1`, `τHT0`
for the inner classes. In the `hfresh_w_concrete` application proof,
replace the outer class equality everywhere by `kap ... i g = c`.
`cut_hq`, `cut_hmark` and `cut_hfs` now supply the first three
components of `hclass`. The scan fee bound `runBlocks ... tScan ≤ b₀ c + 1`,
the stop facts and the four stage estimates must be supplied on these
same fibers. The inner-prefix cost constancy lemmas depend only on the
inner class equality and transfer verbatim. Physical unreadness,
keygen disjointness, scan pricing and the stage coupling remain supplier
obligations.

The current `hfresh_w_concrete` uses the combined signing/keygen
`transcript` for its outer class. A bound on a coarse class cannot be
restricted to a subclass without a further argument. For two
equiprobable points with costs priced at 2 and 0, the bound with
coefficient 1 holds on the entire class and fails on the singleton
containing the first point. An alternate reuse route would establish
that the concrete live transcript fiber equals the wanted cut fiber,
including equality of the terms on both sides of each estimate.

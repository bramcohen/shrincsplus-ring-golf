import Uniform2752FinalPTops2752
/-!
# The usable flag through a record map (UpperLaw §6.2)

UpperLaw §6.2 needs `U = usable (productFail (L2752 D) W K)` to be a function of the exposed
data B (tree records with the judge words, mask, statuses, endpoints, tape), and in particular not of
the installed table ρ. With the rows of `W2752` free in `(ρ, sk)` this is false in general. Here:

* `W2752rec keyRec Ut Us Ub Uo`: the rows read the key only through `keyRec : SecretKey → K` and
  never read ρ (by type). It is `W2752` at `fun _ sk => Ut (keyRec sk)`, …, so every `*_2752` top
  applies to it verbatim.
* `readCells L`: every table coordinate that any fixed set `F` of `L` contains.
* `productFail_rec_rho`, `productFail_rec_congr` (no hypothesis): the failure value at
  `(ρ, sk, x)` depends only on `keyRec sk` and `x` on `readCells (layoutDeep D)`.
* `RecordMap` (NAMED INPUT; B is not defined in Lean): `recB : RawTable × Seed D → B` (the note's `rec`) with the
  identification that equal records give equal key records and equal `x` on `readCells`.
* `mask_measurable`, `usable_measurable`: the failure value and `U` are functions of `recB`.

`RecordMap` alone is satisfiable by `recB = id`; the content that is not vacuous is the ρ-free type of
the rows and `productFail_rec_congr`.

`RecordMap` is a private fine record, not the exposed B0 of UpperLaw §5.1: the mask's `field` takes
`∃ y` agreeing with `x` on `F a`, and `F a` holds the own cells, free completions included, so a
record under which the mask is a function must carry them. Only the decision bit
`usable (productFail …)` is exposed (`Reader2752.decision_factor`).

NAMED INPUTS (for the math owner):
* UpperLaw §6.2 with B = (B0, decision bit): the rest of §6.2 tolerates that one extra bit;
* the key coordinate: with fixed endpoints (one canonical source cell per chain class,
  `ReaderComparison2752`) the instance is `K = Unit` and `keyRec` constant; until then a nontrivial
  `keyRec sk` is a coordinate of the fine record.

`RowsPremise.record` (`Uniform2752SecurityImages2752`, UpperLaw §5.1) alone does not give the §6.2
claim: (a) `record` may read ρ (`record = id` satisfies its fields), so U can still vary with ρ;
(b) it factors each row predicate at the counterfactual table `y`, while the mask's `field` takes
`∃ y` agreeing with `x` on `F a`, so the mask is not a function of `record (ρ, (sk, x))`. The
congruence that works is `x` on `readCells` (`productFail_rec_congr`). `RecordMap` is kept separate
from `RowsPremise`.

Note: `docs/reduction/UsableRecord2752.md`.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

variable {D : Finset Query}

/-- Every coordinate that some fixed set of `L` contains. -/
def readCells (L : Layout D) : Set D :=
  {d | (∃ t, d ∈ L.top.F t) ∨ (∃ s, d ∈ L.suffix.F s) ∨ (∃ b, d ∈ L.branch.F b) ∨
    (∃ p, d ∈ L.leaf.F p)}

/-- A field reads `x` only on `F a`, hence only on any superset of every `F a`. -/
theorem field_eq_of_agree {A : Type} [Fintype A] (F : A → Set D) (W : A → (D → Ans) → Prop)
    {x x' : D → Ans} (h : ∀ a, ∀ d ∈ F a, x d = x' d) : field F W x = field F W x' := by
  ext a
  exact field_congr (h a)

/-- The mask at a fixed layout and witness reads `x` only on `readCells L`. -/
theorem mask_eq_of_agree (L : Layout D) (W : Witness D) {x x' : D → Ans}
    (h : ∀ d ∈ readCells L, x d = x' d) :
    (⟨leafField L W x, field L.branch.F W.branch x, field L.suffix.F W.suffix x,
      field L.top.F W.top x⟩ : Failures) =
    ⟨leafField L W x', field L.branch.F W.branch x', field L.suffix.F W.suffix x',
      field L.top.F W.top x'⟩ := by
  have ht : field L.top.F W.top x = field L.top.F W.top x' :=
    field_eq_of_agree _ _ fun t d hd => h d (Or.inl ⟨t, hd⟩)
  have hs : field L.suffix.F W.suffix x = field L.suffix.F W.suffix x' :=
    field_eq_of_agree _ _ fun s d hd => h d (Or.inr (Or.inl ⟨s, hd⟩))
  have hb : field L.branch.F W.branch x = field L.branch.F W.branch x' :=
    field_eq_of_agree _ _ fun b d hd => h d (Or.inr (Or.inr (Or.inl ⟨b, hd⟩)))
  have hl : leafField L W x = leafField L W x' := by
    have hp : ∀ p, ∀ d ∈ L.leaf.F p, x d = x' d :=
      fun p d hd => h d (Or.inr (Or.inr (Or.inr ⟨p, hd⟩)))
    unfold leafField
    refine Finset.filter_congr fun p _ => and_congr ?_ ?_
    · unfold clear; rw [hb, hs, ht]
    · exact ⟨fun ⟨y, hy, w⟩ => ⟨y, fun d hd => (hy d hd).trans (hp p d hd), w⟩,
        fun ⟨y, hy, w⟩ => ⟨y, fun d hd => (hy d hd).trans (hp p d hd).symm, w⟩⟩
  rw [hl, hb, hs, ht]

variable {K : Type} (keyRec : SecretKey → K)
    (Ut : K → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : K → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : K → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : K → OwnerRow (layoutDeep D))

/-- W* with rows that read the key only through `keyRec` and never read ρ. -/
def W2752rec : Alias29.U2754.Images.RawTable → SecretKey → Witness D :=
  W2752 (fun _ sk => Ut (keyRec sk)) (fun _ sk => Us (keyRec sk)) (fun _ sk => Ub (keyRec sk))
    (fun _ sk => Uo (keyRec sk))

/-- `U` never reads ρ. -/
theorem productFail_rec_rho (ρ ρ' : Alias29.U2754.Images.RawTable) (z : Seed D) :
    productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) (ρ, z) =
      productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) (ρ', z) := rfl

/-- `U` reads only `keyRec sk` and `x` on `readCells (layoutDeep D)`. -/
theorem productFail_rec_congr {z z' : Alias29.U2754.Images.RawTable × Seed D}
    (hk : keyRec z.2.1 = keyRec z'.2.1)
    (hx : ∀ d ∈ readCells (layoutDeep D), z.2.2 d = z'.2.2 d) :
    productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z =
      productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z' := by
  obtain ⟨ρ, sk, x⟩ := z
  obtain ⟨ρ', sk', x'⟩ := z'
  simp only at hk hx
  show mask (L2752 D) (W2752rec keyRec Ut Us Ub Uo ρ) (sk, x) =
    mask (L2752 D) (W2752rec keyRec Ut Us Ub Uo ρ') (sk', x')
  unfold mask
  have hW : W2752rec keyRec Ut Us Ub Uo ρ sk = W2752rec keyRec Ut Us Ub Uo ρ' sk' := by
    simp only [W2752rec, W2752, hk]
  rw [hW]
  exact mask_eq_of_agree _ _ hx

/-- NAMED INPUT. The record map onto the exposed data `B` and the identification: equal records
give equal key records and equal `H` on every coordinate that the mask reads. -/
structure RecordMap (D : Finset Query) (K B : Type) (keyRec : SecretKey → K) where
  recB : Alias29.U2754.Images.RawTable × Seed D → B
  rec_key : ∀ z z', recB z = recB z' → keyRec z.2.1 = keyRec z'.2.1
  rec_cells : ∀ z z', recB z = recB z' → ∀ d ∈ readCells (layoutDeep D), z.2.2 d = z'.2.2 d

/-- The failure value is a function of the records. -/
theorem mask_measurable {B : Type} (R : RecordMap D K B keyRec) :
    ∃ g : B → Failures, ∀ z,
      productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z = g (R.recB z) := by
  refine ⟨fun b => @dite _ (∃ z, R.recB z = b) (Classical.propDecidable _)
    (fun h => productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) h.choose)
    (fun _ => ⟨∅, ∅, ∅, ∅⟩), fun z => ?_⟩
  have h : ∃ z', R.recB z' = R.recB z := ⟨z, rfl⟩
  beta_reduce
  rw [@dif_pos _ (Classical.propDecidable _) h]
  have e := h.choose_spec
  exact productFail_rec_congr keyRec Ut Us Ub Uo (R.rec_key _ _ e.symm) (R.rec_cells _ _ e.symm)

/-- **UpperLaw §6.2.** The usable flag is a function of the records. -/
theorem usable_measurable {B : Type} (R : RecordMap D K B keyRec) :
    ∃ g : B → Prop, ∀ z,
      usable (productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z) ↔ g (R.recB z) := by
  obtain ⟨g, hg⟩ := mask_measurable keyRec Ut Us Ub Uo R
  exact ⟨fun b => usable (g b), fun z => by rw [hg z]⟩

#print axioms productFail_rec_rho
#print axioms productFail_rec_congr
#print axioms mask_measurable
#print axioms usable_measurable
end
end Uniform2752.Reuse.Mask

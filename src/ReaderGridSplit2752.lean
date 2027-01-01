import ReaderPopulation2752
import SignLogInstalledGridUsableRecord2752

/-! # Free-word bijective split, refinement sum, and scalar marker elimination
(`1.1.1.13.9.1`, `1.1.1.13.9.3`, `1.1.1.13.9.4`, `9.1.1.2`)

Formalizes `docs/reduction/GridSplit2752.md` and `docs/reduction/GridMarker2752.md`:
* **§1 (`1.1.1.13.9.3`)**: `splitWordsEquiv`, `splitWords`, and `sumRefinement` (0 extra
  premises: pure bijective split of `Tables D × WordMap F` and finite fibre sum).
* **§2 (`1.1.1.13.9.1`, `9.1.1.2`)**: `Template.expanded_place_bg` (0 extra premises beyond
  `P : Template`, preserving `Place` and common background after unpacking `(P.link n).symm ω`).
* **§3 (`1.1.1.13.9.4`)**: `Allowance.{count, row, missed, total, Inputs, inputs, inputs_iff,
  inputs_iff_array}` (exact scalar and block-array equivalences; `mass` owned by `4.7.2` /
  `carrier_count`, aggregate `(hi, hk)` owned by `5.3` / `4.7.5.1–2`).

Not proved in this file: full `1.1.1.13.9` assembly and `pushRow` / zero-mass pointwise
discharge (`1.1.1.13.9.2`), which remain separate obligations.
-/

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open _root_.Alias29.U2752 (SignerLog)
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Channel (real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Menu.Transport.QueueSite.Layout (Deep ReaderGateP)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

/-! ## 1. Bijective `D` / `F` free-word split and refinement sum (`1.1.1.13.9.2–3`) -/

/-- Explicit bijective split of `Tables D × WordMap F` into `(Tables (D \ F) × WordMap (D ∩ F)) ×
WordMap F` whose second projection is `(swapCells z w).2` (`GridSplit2752.md` §1). -/
def splitWordsEquiv (D F : Finset Query) :
    Tables D × WordMap F ≃ (Tables (D \ F) × WordMap (D ∩ F)) × WordMap F where
  toFun p :=
    ((fun q => p.1 ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩,
      fun q => p.2 ⟨q.val, (Finset.mem_inter.mp q.property).2⟩),
     fun q => if h : q.val ∈ D then p.1 ⟨q.val, h⟩ else p.2 q)
  invFun x :=
    (fun q => if h : q.val ∈ F then x.2 ⟨q.val, h⟩
              else x.1.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, h⟩⟩,
     fun q => if h : q.val ∈ D then x.1.2 ⟨q.val, Finset.mem_inter.mpr ⟨h, q.property⟩⟩
              else x.2 q)
  left_inv := by
    rintro ⟨z, w⟩
    apply Prod.ext
    · funext q
      by_cases h : q.val ∈ F
      · simp only [dif_pos h, dif_pos q.property]
      · simp only [dif_neg h]
    · funext q
      by_cases h : q.val ∈ D
      · simp only [dif_pos h]
      · simp only [dif_neg h]
  right_inv := by
    rintro ⟨⟨a, b⟩, v⟩
    apply Prod.ext
    · apply Prod.ext
      · funext q
        have hnf : q.val ∉ F := (Finset.mem_sdiff.mp q.property).2
        simp only [dif_neg hnf]
      · funext q
        have hd : q.val ∈ D := (Finset.mem_inter.mp q.property).1
        simp only [dif_pos hd]
    · funext q
      by_cases h : q.val ∈ D
      · simp only [dif_pos h, dif_pos q.property]
      · simp only [dif_neg h]

/-- Existence form of `splitWordsEquiv` matching `GridSplit2752.md` (`1.1.1.13.9.3`). -/
theorem splitWords (D F : Finset Query) :
    ∃ e : Tables D × WordMap F ≃ (Tables (D \ F) × WordMap (D ∩ F)) × WordMap F,
      ∀ z w, (e (z, w)).2 = (swapCells z w).2 :=
  ⟨splitWordsEquiv D F, fun _ _ => rfl⟩

/-- Finite refinement sum over `e : X ≃ E × W × S` (`GridSplit2752.md` §1, `1.1.1.13.9.2–3`). -/
theorem sumRefinement {X E W S : Type}
    [Fintype X] [Fintype E] [Fintype W] [Fintype S]
    (e : X ≃ E × W × S) (f : W → S → ℚ) :
    (∑ x, f (e x).2.1 (e x).2.2) =
      (Fintype.card E : ℚ) * ∑ w, ∑ d, f w d := by
  rw [Fintype.sum_equiv e _ (fun y => f y.2.1 y.2.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## 2. Expanded `Place` and common background on `Template.expanded` (`1.1.1.13.9.1`, `9.1.1.2`) -/

/-- After unpacking the single inverse link `(P.link n).symm ω` before any column choice, every
column gate of `P.expanded n back` satisfies `Place` with the same common background, families,
layer, tree, labels, and suffix (`1.1.1.13.9.1`, `9.1.1.2`). -/
theorem Template.expanded_place_bg
    {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query}
    {R : Type} [Fintype R] (P : Template K V (eligible F T a D R))
    (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)
    (ω : {w // (P.expanded n back).usable w}) (i j : Half) :
    let B := P.expanded n back
    let u := ((P.link n).symm ω).1
    let g := B.gate ω i j
    g.Δ = P.layer u ∧ g.fams = (P.gate u i j).fams ∧ g.bg = (P.gate u i j).bg ∧
      g.sk = key i j ∧
      Place g.fams g.Δ g.bg g.sk g.T :=
  ⟨(P.expanded n back).hd ω i j, rfl, rfl, (P.expanded n back).hk ω i j,
    ((P.expanded n back).gate ω i j).place⟩

/-! ## 3. Exact scalar and array marker elimination (`1.1.1.13.9`, `1.1.1.13.9.4`) -/

namespace Allowance
variable {Ω : Type} (live : Ω → Prop) (star mid : Ω → Half → Half → ℚ)

def count (o : Ω) (i j : Half) : ℚ :=
  (star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o)) / 119808

theorem row (o : Ω) :
    119808 * (∑ i, ∑ j, count live star mid o i j) =
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o) := by
  have card : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
  have cell (i j : Half) : 119808 * count live star mid o i j =
      star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o) := by
    unfold count
    ring
  simp only [Finset.mul_sum, cell, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card, Nat.cast_pow, Nat.cast_ofNat]
  ring

variable [Fintype Ω]

theorem missed : (∑ o, ind (¬ live o)) = (Fintype.card {o // ¬ live o} : ℚ) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => ¬ live z)]
  have full : (∑ z : {o // ¬ live o}, ind (¬ live z.val)) = ∑ _ : {o // ¬ live o}, (1 : ℚ) :=
    sum_congr rfl (fun z _ => if_pos z.property)
  have zero : (∑ z : {o // ¬ ¬ live o}, ind (¬ live z.val)) = 0 :=
    sum_eq_zero (fun z _ => if_neg z.property)
  rw [full, zero, add_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem total {ε : ℚ}
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    119808 * (∑ o, ∑ i, ∑ j, count live star mid o i j) =
      (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  rw [mul_sum]
  simp_rw [row live star mid]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, missed live, mass]
  push_cast
  ring

def Inputs (I : Ω → Half → Half → Prop) : Prop :=
  (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, count live star mid o i j) ∧
  ∀ o, 119808 * (∑ i, ∑ j, count live star mid o i j) ≤
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o)

theorem inputs {ε : ℚ} (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (I : Ω → Half → Half → Prop) {k : ℚ}
    (hi : (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 + 119808 * Short2755.Windows.floorQ * k)
    (hk : 119808 * k ≤ (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) :
    Inputs live star mid I := by
  refine ⟨hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)),
    fun o => (row live star mid o).le⟩
  · rw [← total live star mid mass] at hk
    exact le_of_mul_le_mul_left hk (by norm_num)
  · unfold Short2755.Windows.floorQ
    positivity

/-- Exact scalar equivalence (`GridMarker2752.md` §1, `1.1.1.13.9.4`). -/
theorem inputs_iff (I : Ω → Half → Half → Prop) {ε : ℚ}
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    Inputs live star mid I ↔
    ∃ k : ℚ,
      (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
          119808 * Short2755.Windows.floorQ * k ∧
      119808 * k ≤
        (∑ o, ∑ i, ∑ j, star o i j) +
        119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  constructor
  · intro h
    exact ⟨∑ o, ∑ i, ∑ j, count live star mid o i j, h.1, (total live star mid mass).le⟩
  · rintro ⟨k, hi, hk⟩
    exact inputs live star mid mass I hi hk

/-- Exact block-array witness equivalence (`GridMarker2752.md` §2, `1.1.1.13.9.4`). -/
theorem inputs_iff_array (I : Ω → Half → Half → Prop) {ε : ℚ}
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    Inputs live star mid I ↔
    ∃ Kc : Ω → Half → Half → ℚ,
      (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
          119808 * Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
      ∀ o, 119808 * (∑ i, ∑ j, Kc o i j) ≤
        (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o) := by
  constructor
  · intro h
    exact ⟨count live star mid, h.1, h.2⟩
  · rintro ⟨Kc, hi, hkb⟩
    refine inputs live star mid mass I hi ?_
    have hsum : ∑ o, 119808 * (∑ i, ∑ j, Kc o i j) ≤
        ∑ o, ((∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
          3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o)) :=
      Finset.sum_le_sum fun o _ => hkb o
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      missed live, mass] at hsum
    have heq : (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (ε * Fintype.card Ω) =
        (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
      push_cast
      ring
    rwa [heq] at hsum

end Allowance

#print axioms splitWordsEquiv
#print axioms splitWords
#print axioms sumRefinement
#print axioms Template.expanded_place_bg
#print axioms Allowance.row
#print axioms Allowance.missed
#print axioms Allowance.total
#print axioms Allowance.inputs
#print axioms Allowance.inputs_iff
#print axioms Allowance.inputs_iff_array

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

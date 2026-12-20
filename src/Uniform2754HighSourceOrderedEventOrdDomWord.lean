import Uniform2754HighSourceOrderedEventOrdDomCore
import Mathlib.Tactic.Linarith

/-! A non-isolated cyclic target contributes its ordinary run weight to the trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def state (P : Finset Coord) (v : Coord) : St :=
  if v ∈ P then if v-1 ∈ P then .O2 else .O1 else .E

def factor (u : ℝ) (a : Coord → ℝ) (P : Finset Coord) (v : Coord) : ℝ :=
  if v ∈ P then (if v-1 ∈ P then 1 else u) * a v else 1

def Paired (P : Finset Coord) : Prop := ∀ v ∈ P, v-1 ∈ P ∨ v+1 ∈ P

theorem advance_word {u : ℝ} {a : Coord → ℝ} (ha : ∀ v, 0 ≤ a v)
    {P : Finset Coord} (hp : Paired P) (v : Coord) (M : Mat) (hn : ∀ i j, 0 ≤ M i j)
    (i : St) :
    M i (state P (v-1)) * factor u a P v ≤
      (if v ∈ P then onSite u (a v) M else off M) i (state P v) := by
  by_cases hv : v ∈ P
  · by_cases h : v-1 ∈ P
    · simp only [factor, state, hv, h, if_true, one_mul, onSite]
      split
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hn _ _)) (ha _)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hn _ _)) (ha _)
    · simp [factor, state, hv, h, onSite, mul_assoc]
  · by_cases h : v-1 ∈ P
    · have he := (hp _ h).resolve_right (by simpa using hv)
      simpa [factor, state, hv, h, he, off] using
        (le_add_of_nonneg_left (hn i .E) : M i .O2 ≤ M i .E + M i .O2)
    · simpa [factor, state, hv, h, off] using
        (le_add_of_nonneg_right (hn i .O2) : M i .E ≤ M i .E + M i .O2)

theorem partial_weight {u : ℝ} {a : Coord → ℝ} (hu : 0 ≤ u) (ha : ∀ v, 0 ≤ a v)
    {P : Finset Coord} (hp : Paired P) (c : Coord) {n : ℕ} (hn : n ≤ 2049) :
    ∏ v ∈ win c n, factor u a P v ≤
      oneWord c u a P n (state P (c-1)) (state P (c+n-1)) := by
  induction n with
  | zero => simp [win, oneWord, unit]
  | succ n ih =>
    have hf : 0 ≤ factor u a P (c+n) := by
      unfold factor
      split_ifs <;> first | exact zero_le_one | exact mul_nonneg hu (ha _)
                          | exact mul_nonneg zero_le_one (ha _)
    rw [win_right, prod_insert (fresh c hn), mul_comm, oneWord, Nat.cast_succ,
        ← add_assoc, add_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) hf).trans
      (advance_word ha hp _ _ (word_nn hu ha c P n) _)

theorem tr_ge {M : Mat} (hm : ∀ i j, 0 ≤ M i j) (i : St) : M i i ≤ tr M := by
  have := hm .E .E
  have h₁ := hm .O1 .O1
  have h₂ := hm .O2 .O2
  cases i <;> unfold tr <;> linarith

theorem factor_product (u : ℝ) (a : Coord → ℝ) (P : Finset Coord) :
    u ^ (cstarts P).card * ∏ v ∈ P, a v = ∏ v : Coord, factor u a P v := by
  have eq : ∀ x, factor u a P x =
      (if x ∈ cstarts P then u else 1) * (if x ∈ P then a x else 1) := by
    intro x
    by_cases h₁ : x ∈ P <;> by_cases h₂ : x-1 ∈ P <;>
      simp [factor, mem_cstarts, h₁, h₂]
  simp only [eq, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter,
    prod_const]

theorem weight_trace {u : ℝ} {a : Coord → ℝ} (hu : 0 ≤ u) (ha : ∀ v, 0 ≤ a v)
    {P : Finset Coord} (hp : Paired P) (c : Coord) :
    u ^ (cstarts P).card * ∏ v ∈ P, a v ≤ tr (oneWord c u a P 2049) := by
  have h := partial_weight hu ha hp c (n := 2049) le_rfl
  have he : c + ((2049 : ℕ) : Coord) - 1 = c-1 := by
    rw [show ((2049 : ℕ) : Coord) = 0 by exact ZMod.natCast_self 2049, add_zero]
  rw [he, win_full] at h
  refine le_trans (le_of_eq ?_) (h.trans (tr_ge (word_nn hu ha c P 2049) _))
  exact factor_product u a P

#print axioms weight_trace
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder

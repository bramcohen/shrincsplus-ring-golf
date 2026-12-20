import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum.Basic
namespace Alias29.Transform
open Finset Fintype
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
/-- A send of digit d contributes d+1, a visit contributes the maximum,
and an absent input contributes zero. -/
def delta (a b : ℕ) : ℚ := (if a = b then 1 else 0) - (if a = b+1 then 1 else 0)
theorem axis (n a h : ℕ) (ha : a ≤ n) :
    (∑ b ∈ range (n+1), if h ≤ b then delta a b else 0) = if h = a then 1 else 0 := by
  have e (b : ℕ) : (if h ≤ b then delta a b else 0) =
      (if a = b then (if h ≤ a then 1 else 0 : ℚ) else 0) -
      (if a-1 = b then (if h < a then 1 else 0 : ℚ) else 0) := by
    unfold delta
    split_ifs <;> first | omega | norm_num
  simp only [e, sum_sub_distrib, Finset.sum_ite_eq, mem_range,
    if_pos (show a < n+1 by omega), if_pos (show a-1 < n+1 by omega)]
  split_ifs <;> first | omega | norm_num

variable {U : Type} [Fintype U] [DecidableEq U]
def box (n : U → ℕ) := piFinset fun i => range (n i+1)
theorem inside (n a : U → ℕ) : a ∈ box n ↔ a ≤ n := by
  simp only [box,mem_piFinset,mem_range,Nat.lt_succ_iff,Pi.le_def]
def coeff (n : U → ℕ) (f : (U → ℕ) → ℚ) (b : U → ℕ) :=
  ∑ a ∈ box n, f a * ∏ i, delta (a i) (b i)
theorem basis (n a h : U → ℕ) (ha : a ≤ n) :
    (∑ b ∈ box n, if h ≤ b then ∏ i, delta (a i) (b i) else 0) =
    if h = a then 1 else 0 := by
  classical
  have e (b : U → ℕ) :
      (if h ≤ b then ∏ i, delta (a i) (b i) else 0) =
      ∏ i, if h i ≤ b i then delta (a i) (b i) else 0 := by
    by_cases g : h ≤ b
    · rw [if_pos g]
      exact prod_congr rfl fun i _ => (if_pos (g i)).symm
    rw [if_neg g]
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, h i ≤ b i from g)
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [e,box]
  rw [← Finset.prod_univ_sum (fun i => range (n i+1)) (fun i b => if h i ≤ b then delta (a i) b else 0)]
  simp_rw [fun i => axis (n i) (a i) (h i) (ha i)]
  by_cases g : h = a
  · simp [g]
  rw [if_neg g]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp g
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem invert (n h : U → ℕ) (hh : h ≤ n) (f : (U → ℕ) → ℚ) :
    (∑ b ∈ box n, if h ≤ b then coeff n f b else 0) = f h := by
  classical
  calc
    _ = ∑ b ∈ box n, ∑ a ∈ box n, f a * (if h ≤ b then ∏ i, delta (a i) (b i) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : h ≤ b <;> simp [hb,coeff]
    _ = ∑ a ∈ box n, if h = a then f a else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_sum,basis n a h ((inside _ _).mp ha)]
      split <;> simp
    _ = _ := by simp [(inside n h).mpr hh]
#print axioms invert
end
end Alias29.Transform

import Uniform2754OrdinaryHistoryProbeWeightedDark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Sparse
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
theorem capped (d : X) (u : X → ℚ) (z M : I → ℚ) (p : I → X → ℚ)
    (fee : (I → X) → ℚ) (tbl : (I → Bool) → ℚ)
    (u0 : ∀ x,0 ≤ u x) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x ≤ M i)
    (dom : ∀ i x,x ≠ d → p i x ≤ M i * (z i * u x))
    (f0 : ∀ x,0 ≤ fee x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y)
    (tab : ∀ a,paid d u fee a ≤ tbl a) :
    (∑ x,fee x * ∏ i,p i (x i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,tbl a * ∏ i,chooseP (z i) (a i) := by
  have m0 (i : I) : 0 ≤ M i := (sum_nonneg fun x _ => p0 i x).trans (pm i)
  let q := fun i x => if x = d then 1 - (∑ y, p i y) / M i + p i d / M i else p i x / M i
  have om (i : I) : (∑ y,p i y) / M i ≤ 1 := by
    by_cases h : M i = 0
    · simp [h]
    exact (div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm h))).mpr (by simpa using pm i)
  have q0 (i : I) (x : X) : 0 ≤ q i x := by
    dsimp [q]
    split
    · exact add_nonneg (sub_nonneg.mpr (om i)) (div_nonneg (p0 _ _) (m0 i))
    exact div_nonneg (p0 _ _) (m0 i)
  have qm (i : I) : ∑ x,q i x = 1 := by
    have e (x : X) : q i x = (if x=d then 1-(∑ y,p i y)/M i else 0) + p i x / M i := by
      by_cases h : x=d <;> simp [q,h]
    simp_rw [e]
    rw [sum_add_distrib,←sum_div]
    simp
  have qd (i : I) (x : X) (h : x ≠ d) : q i x ≤ z i * u x := by
    dsimp [q]
    rw [if_neg h]
    by_cases e : M i = 0
    · have t := dom i x h
      have w : 0 ≤ u x → 0 ≤ z i * u x := mul_nonneg (z0 i)
      simp [e]
      exact w (u0 x)
    rw [div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm e)),mul_comm]
    exact dom i x h
  have cp (i : I) (x : X) : p i x ≤ M i * q i x := by
    by_cases e : M i = 0
    · rw [e,zero_mul]
      exact (single_le_sum (f:=p i) (fun y _ => p0 i y) (mem_univ x)).trans ((pm i).trans e.le)
    dsimp [q]
    split
    · rename_i h
      subst x
      rw [mul_add,mul_div_cancel₀ _ e]
      exact le_add_of_nonneg_left (mul_nonneg (m0 i) (sub_nonneg.mpr (om i)))
    rw [mul_div_cancel₀ _ e]
  refine le_trans (b := (∏ i,M i) * ∑ x,fee x * ∏ i,q i (x i)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun i _ => p0 i _) (fun i _ => cp i _)) (f0 x)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => m0 i)
  refine (weighted d u z q fee (u0 d) um z0 z1 q0 qm qd growth).trans ?_
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right (tab a)
  apply prod_nonneg
  intro i _
  unfold chooseP
  split
  · exact z0 i
  exact sub_nonneg.mpr (z1 i)
#print axioms capped
end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

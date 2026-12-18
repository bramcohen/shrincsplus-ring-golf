import Uniform2754OrdinaryHistoryProbeCutMatrix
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

def transport (d : X) (p q : X → ℚ) (x y : X) : ℚ :=
  if x = d then q y - (if y = d then 0 else p y) else if x = y then p x else 0

theorem raiseDark (d : X) (p q : I → X → ℚ) (fee : (I → X) → ℚ)
    (p0 : ∀ i x, 0 ≤ p i x) (qd : ∀ i, 0 ≤ q i d)
    (eq : ∀ i, ∑ x,p i x = ∑ x,q i x) (dom : ∀ i x, x ≠ d → p i x ≤ q i x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y) :
    (∑ x, fee x * ∏ i,p i (x i)) ≤ (∑ y, fee y * ∏ i,q i (y i)) := by
  let T := fun i => transport d (p i) (q i)
  have ep (i : I) (x : X) : p i x = ∑ y, T i x y := by
    by_cases h : x = d
    · subst x
      have e (y : X) : (if y = d then 0 else p i y) = p i y - (if y = d then p i y else 0) := by
        split <;> simp
      simp only [T,transport,if_true,e,sum_sub_distrib,←eq]
      simp
    simp [T,transport,h]
  have eq' (i : I) (y : X) : q i y = ∑ x, T i x y := by
    have e (x : X) : T i x y =
        (if x = d then q i y - (if y = d then 0 else p i y) else 0) +
        (if x = y then (if y = d then 0 else p i y) else 0) := by
      by_cases h : x = y
      · subst x
        by_cases g : y = d <;> simp [T,transport,g]
      simp [T,transport,h]
    simp [e,sum_add_distrib]
  simp_rw [ep,eq',←show ∀ (x : I → X), (∑ y : I → X, ∏ i,T i (x i) (y i)) =
       ∏ i,∑ a,T i (x i) a from fun x => (Fintype.prod_sum (fun i y => T i (x i) y)).symm]
  have e (y : I → X) : (∏ i,∑ a,T i a (y i)) = ∑ x : I → X, ∏ i,T i (x i) (y i) :=
    Fintype.prod_sum (fun i x => T i x (y i))
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro x _
  by_cases h : ∀ i,x i = d ∨ x i = y i
  · apply mul_le_mul_of_nonneg_right (growth x y h)
    apply prod_nonneg
    intro i _
    dsimp [T,transport]
    split_ifs with _ b
    · rw [b,sub_zero];exact qd i
    · exact sub_nonneg.mpr (dom _ _ b)
    · exact p0 _ _
    · exact le_rfl
  push Not at h
  obtain ⟨i,u,v⟩ := h
  have t : (∏ i,T i (x i) (y i)) = 0 := prod_eq_zero (mem_univ i) (by simp [T,transport,u,v])
  simp [t]

#print axioms raiseDark
end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

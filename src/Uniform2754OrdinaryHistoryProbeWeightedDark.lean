import Uniform2754OrdinaryHistoryProbeDark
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

def dark (d x : X) : ℚ := if x = d then 1 else 0
def chooseP (z : ℚ) (b : Bool) : ℚ := if b then z else 1-z
def gate (d : X) (u : X → ℚ) (b : Bool) (x : X) : ℚ := if b then u x else dark d x
def paid (d : X) (u : X → ℚ) (fee : (I → X) → ℚ) (a : I → Bool) :=
  ∑ x,fee x * ∏ i,gate d u (a i) (x i)

theorem weighted (d : X) (u : X → ℚ) (z : I → ℚ) (p : I → X → ℚ)
    (fee : (I → X) → ℚ)
    (u0 : 0 ≤ u d) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x = 1)
    (dom : ∀ i x,x ≠ d → p i x ≤ z i * u x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y) :
    (∑ x,fee x * ∏ i,p i (x i)) ≤
    ∑ a : I → Bool,paid d u fee a * ∏ i,chooseP (z i) (a i) := by
  let q := fun i x => ∑ b : Bool,gate d u b x * chooseP (z i) b
  have e (i : I) (x : X) : q i x = z i * u x + (1 - z i) * dark d x := by
    simp [q,Fintype.sum_bool,gate,chooseP,mul_comm]
  have t (i : I) : 0 ≤ q i d := by
    rw [e]
    exact add_nonneg (mul_nonneg (z0 i) u0) (mul_nonneg (sub_nonneg.mpr (z1 i)) (by simp [dark]))
  have m (i : I) : ∑ x,p i x = ∑ x,q i x := by
    simp_rw [e]
    rw [pm,sum_add_distrib,←mul_sum,←mul_sum,um]
    simp [dark]
  have c (i : I) (x : X) (h : x ≠ d) : p i x ≤ q i x := by
    rw [e]
    simpa [dark,h] using dom i x h
  refine le_trans (raiseDark d p q fee p0 t m c growth) (le_of_eq ?_)
  have prodEq (x : I → X) : (∏ i,q i (x i)) = ∑ a : I → Bool,∏ i,
      gate d u (a i) (x i) * chooseP (z i) (a i) :=
    Fintype.prod_sum (fun i b => gate d u b (x i) * chooseP (z i) b)
  simp_rw [prodEq,mul_sum,prod_mul_distrib]
  rw [sum_comm]
  simp [paid,sum_mul,mul_assoc]

#print axioms weighted
end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

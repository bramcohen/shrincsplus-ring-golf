import Uniform2754OrdinaryHistoryProbeCapped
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

def extendOne (d : X) (u : X → ℚ) (M b : ℚ) (f : X → ℚ) :=
  M * f d + b * ((∑ x,u x * f x) - f d)

theorem single (d : X) (p u : X → ℚ) (M b : ℚ) (f : X → ℚ)
    (mass : ∑ x,p x ≤ M) (um : ∑ x,u x = 1)
    (cap : ∀ x,x ≠ d → p x ≤ b * u x) (f0 : 0 ≤ f d)
    (more : ∀ x,f d ≤ f x) :
    (∑ x,p x * f x) ≤ extendOne d u M b f := by
  have e : (∑ x,p x * f x) = (∑ x,p x) * f d + ∑ x,p x * (f x-f d) := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  have h : (∑ x,u x * f x) - f d = ∑ x,u x * (f x-f d) := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,um,one_mul]
  rw [e,extendOne,h,mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right mass f0)
  apply sum_le_sum
  intro x _
  by_cases hx : x=d
  · simp [hx]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap x hx) (sub_nonneg.mpr (more x))

def oneBill (d : X) (u : X → ℚ) (M b : ℚ) (fee : X → (I → X) → ℚ) (a : I → Bool) :=
  extendOne d u M b fun x => paid d u (fee x) a

theorem oneMore (d : X) (u : X → ℚ) (z M : I → ℚ) (p : I → X → ℚ)
    (fee : X → (I → X) → ℚ)
    (u0 : ∀ x,0 ≤ u x) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x ≤ M i)
    (dom : ∀ i x,x ≠ d → p i x ≤ M i * (z i * u x))
    (f0 : ∀ x a,0 ≤ fee x a)
    (growth : ∀ w x y, (∀ i,x i = d ∨ x i = y i) → fee w x ≤ fee w y)
    (q : X → ℚ) (W b : ℚ) (q0 : ∀ x,0 ≤ q x) (mass : ∑ x,q x ≤ W)
    (cap : ∀ x,x ≠ d → q x ≤ b * u x) (more : ∀ x a,fee d a ≤ fee x a) :
    (∑ x,q x * ∑ y,fee x y * ∏ i,p i (y i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,oneBill d u W b fee a * ∏ i,chooseP (z i) (a i) := by
  have h (x : X) := capped d u z M p (fee x) (paid d u (fee x))
    u0 um z0 z1 p0 pm dom (f0 x) (growth x) (fun _ => le_rfl)
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q0 x)) ?_
  simp_rw [←mul_assoc,show ∀ x, q x * (∏ i,M i) = (∏ i,M i) * q x from fun _ => mul_comm _ _,mul_assoc]
  rw [←mul_sum]
  have m0 (i : I) : 0 ≤ M i := (sum_nonneg fun x _ => p0 i x).trans (pm i)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => m0 i)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  simp_rw [←mul_assoc,←sum_mul]
  apply mul_le_mul_of_nonneg_right
  · have g (x : I → X) : 0 ≤ ∏ i,gate d u (a i) (x i) := by
      apply prod_nonneg
      intro i _
      unfold gate dark
      split_ifs <;> first | exact u0 _ | norm_num
    apply single d q u W b (fun x => paid d u (fee x) a) mass um cap
    · exact sum_nonneg fun x _ => mul_nonneg (f0 d x) (g x)
    intro y
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (more y x) (g x)
  apply prod_nonneg
  intro i _
  unfold chooseP
  split
  · exact z0 i
  exact sub_nonneg.mpr (z1 i)

#print axioms single
#print axioms oneMore
end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

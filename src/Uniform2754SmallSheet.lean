import Uniform2754SmallProduct
namespace Uniform2754.Small.Digits
open Finset ChainActive Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Paired.ChainHistory
open scoped Classical
noncomputable section
attribute [local instance] kindFinite
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {J : Type} [Fintype J] [DecidableEq J]

def layer (g : (J → Kind) → ℤ) (a c : ℕ) :=
  ∑ y, if population y .one=a ∧ population y .two=c then g y else 0

theorem regroup (s : ℕ) (hs : Fintype.card J=s) (drop : Bool) (g : (J → Kind) → ℤ) :
    linear s (fun a c => if (if drop then a+c < s else a+c ≤ s) then layer g a c else 0) =
      ∑ y, if drop=true ∧ population y .one + population y .two = s then 0
      else g y * monomial s (population y .one) (population y .two) := by
  unfold linear layer
  simp_rw [ite_sum_zero, sum_mul]
  simp_rw [sum_comm (s:=range (s+1)) (t:=univ)]
  apply sum_congr rfl; intro y _
  have h : population y .one + population y .two ≤ s := by
    change size y .one + size y .two ≤ s
    have := sizes y
    omega
  rw [sum_eq_single_of_mem (population y .two) (by simp;omega)]
  · rw [sum_eq_single_of_mem (population y .one) (by simp;omega)]
    · cases drop <;> simp [h] <;> split_ifs <;> first | rfl | omega
    intro a _ ha
    simp [Ne.symm ha]
  intro c _ hc
  simp [Ne.symm hc]

def evaluate (s : ℕ) (drop : Bool) (e : J → Kind → ℕ) :=
  poly s true e - if drop then poly s false e else 0

theorem eval_eq (s : ℕ) (hs : Fintype.card J=s) (drop : Bool) (e : J → Kind → ℕ) :
    evaluate s drop e =
      ∑ y : J → Kind, if drop=true ∧ population y .one + population y .two = s then 0
        else ((∏ j, e j (y j) : ℕ) : ℤ) * monomial s (population y .one) (population y .two) := by
  unfold evaluate
  cases drop
  · simp [expand s true e hs]
  simp only [expand _ _ e hs, if_true, ←sum_sub_distrib]
  apply sum_congr rfl;intro y _
  by_cases h : population y .one + population y .two = s <;> simp [h]

theorem sheet {T : Type} (D : Finset T) (w : T → ℤ)
    (e : T → J → Kind → ℕ) (s : ℕ) (hs : Fintype.card J=s) (drop : Bool) :
    linear s (fun a c => if (if drop then a+c < s else a+c ≤ s) then
      layer (fun y => ∑ t ∈ D, w t * ((∏ j, e t j (y j):ℕ):ℤ)) a c else 0) =
    ∑ t ∈ D, w t * evaluate s drop (e t) := by
  rw [regroup s hs]
  simp_rw [eval_eq s hs, mul_sum]
  rw [sum_comm (s:=D)]
  apply sum_congr rfl;intro y _
  split <;> simp_all [sum_mul,mul_assoc]

#print axioms sheet
end
end Uniform2754.Small.Digits

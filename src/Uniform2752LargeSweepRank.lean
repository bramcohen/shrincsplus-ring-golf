import Uniform2752LargeSweepWalk
import Mathlib.Data.Finset.Powerset

/-! Restore the positive word sum before bounding a signed rank expansion. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

variable {X : Type}

def coefficient (rate : Fin 4 → ℚ) (S : Finset (Fin 4)) : ℚ :=
  ∏ i ∈ S, (rate i - 1)

theorem expand_mask (rate : Fin 4 → ℚ) (A : Finset (Fin 4)) :
    ∏ i ∈ A, rate i = ∑ S ∈ A.powerset, coefficient rate S := by
  have h := Finset.prod_add (fun i => rate i - 1) (fun _ => (1 : ℚ)) A
  simpa [coefficient] using h

def rankCost (samples : Finset X) (mass : X → ℚ) (miss : X → Finset (Fin 4))
    (rate : Fin 4 → ℚ) : ℚ :=
  ∑ S ∈ (univ : Finset (Fin 4)).powerset, coefficient rate S *
    ∑ x ∈ samples.filter (fun x => S ⊆ miss x), mass x

theorem rank_eq (samples : Finset X) (mass : X → ℚ) (miss : X → Finset (Fin 4))
    (rate : Fin 4 → ℚ) :
    rankCost samples mass miss rate = ∑ x ∈ samples, mass x * ∏ i ∈ miss x, rate i := by
  unfold rankCost
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have filter_eq : (univ : Finset (Fin 4)).powerset.filter (fun S => S ⊆ miss x) =
      (miss x).powerset := by ext; simp
  rw [← sum_filter,filter_eq,expand_mask,mul_sum]
  exact sum_congr rfl fun S _ => mul_comm _ _

theorem rank_nonneg (samples : Finset X) (mass : X → ℚ) (miss : X → Finset (Fin 4))
    (rate : Fin 4 → ℚ) (hm : ∀ x ∈ samples, 0 ≤ mass x) (hr : ∀ i, 0 ≤ rate i) :
    0 ≤ rankCost samples mass miss rate := by
  rw [rank_eq]
  exact sum_nonneg fun x hx => mul_nonneg (hm x hx) (prod_nonneg fun i _ => hr i)

#print axioms rank_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix

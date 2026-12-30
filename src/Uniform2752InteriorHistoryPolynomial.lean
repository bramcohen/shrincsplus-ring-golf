import Uniform2752InteriorBandCore
import Mathlib

/-! Read the concrete tail recurrence as the weighted distribution
of survivor counts. The two branches are exit and survival. -/
namespace Uniform2752InteriorBandCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem step_zero (v : List ℕ) (x y : ℕ) :
    (step v x y).getD 0 0 = v.getD 0 0 * x := by
  cases v
  · exact (Nat.zero_mul x).symm
  · rfl

theorem step_succ (v : List ℕ) (x y h : ℕ) :
    (step v x y).getD (h+1) 0 = v.getD (h+1) 0 * x + v.getD h 0 * y := by
  induction h generalizing v with
  | zero =>
    cases v with
    | nil => simp [step,List.getD_eq_getElem?_getD]
    | cons a v => cases v <;> rfl
  | succ h ih =>
    cases v with
    | nil => simp [step,List.getD_eq_getElem?_getD]
    | cons a v =>
      cases v with
      | nil => simp [step,List.getD_eq_getElem?_getD]
      | cons b v => exact ih (b::v)

variable {X Y : Type} [Fintype X] [Fintype Y]

def Profile (v : List ℕ) (count : X → ℕ) (mass : X → ℕ) : Prop :=
  ∀ h, (∑ a, if count a = h then mass a else 0) = v.getD h 0

theorem empty_profile : Profile [1] (fun _ : Unit => 0) (fun _ => 1) := by
  intro h
  cases h <;> simp [List.getD_eq_getElem?_getD]

theorem Profile.extend {v : List ℕ} {count mass : X → ℕ}
    (old : Profile v count mass) (survives : Y → Bool) (w : Y → ℕ)
    {x y : ℕ} (exit : (∑ b, if survives b then 0 else w b) = x)
    (stay : (∑ b, if survives b then w b else 0) = y) :
    Profile (step v x y) (fun p : X × Y => count p.1 + (survives p.2).toNat)
      (fun p => mass p.1 * w p.2) := by
  intro h
  rw [Fintype.sum_prod_type]
  cases h with
  | zero =>
    rw [step_zero,← old 0,← exit,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    cases e : survives b <;> simp [e,ite_mul]
  | succ h =>
    rw [step_succ,← old (h+1),← old h,← exit,← stay,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    cases e : survives b <;> simp [e,ite_mul]

#print axioms step_zero
#print axioms step_succ
#print axioms empty_profile
#print axioms Profile.extend
end
end Uniform2752InteriorBandCore

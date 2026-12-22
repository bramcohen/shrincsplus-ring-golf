import Uniform2754IncompleteD1ThinHorner

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below)

theorem oldSlot (i j c x : ℕ) (support : c < i → x = 0) :
    (c-j) * (i.choose j * x) =
      i.choose j * ((c-i)*x) + (j+1) * (i.choose (j+1) * x) := by
  by_cases h : c < i
  · simp [support h]
  rw [←Nat.mul_assoc (j+1),Nat.mul_comm (j+1),Nat.choose_succ_right_eq]
  by_cases le : j ≤ i
  · rw [show c-j = c-i+(i-j) by omega,add_mul]
    ac_rfl
  simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]

/-- The difference is exact on supported input. Subtract before rounding. -/
theorem oldHorner {w n k b : ℕ} {x : ℕ → ℕ} (pad : k+b+1 ≤ w)
    (src : ∀ i < k, Below w (2^b) (x i))
    (j d c : ℕ) (hd : d < n) (support : ∀ i < k, c < i → digit w d (x i) = 0) :
    let y := thinHorner w n k x
    (c-j) * digit w (j*n+d) y - (j+1) * digit w ((j+1)*n+d) y =
      ∑ i ∈ range k, i.choose j * ((c-i) * digit w d (x i)) := by
  have eq := (thinHornerRead (n:=n) pad src).2
  dsimp only
  rw [eq j d hd,eq (j+1) d hd]
  apply Nat.sub_eq_of_eq_add
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i hi => oldSlot i j c _ (support i (mem_range.mp hi))

#print axioms oldHorner
end Uniform2754.D1.Fresh

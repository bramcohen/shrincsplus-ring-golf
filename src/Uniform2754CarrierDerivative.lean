import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Factor the first roll at fixed group, opened count, mask and output
center count. The source includes the group and load cutoffs as zeros.
The remaining index y counts unused labels before adding new marks. -/
namespace Uniform2754.CarrierDerivative
open Finset
noncomputable section

def rise (y : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (y+1) * rise (y+1) t

theorem rise_add (y l r : ℕ) : rise y (l+r) = rise y l * rise (y+l) r := by
  induction l generalizing y with
  | zero => simp [rise]
  | succ l ih =>
    rw [Nat.succ_add,rise,ih,rise,Nat.mul_assoc,show y+1+l = y+l.succ by omega]

theorem rise_factorial (y t : ℕ) : rise y t * y.factorial = (y+t).factorial := by
  induction t generalizing y with
  | zero => simp [rise]
  | succ t ih =>
    rw [rise,mul_comm (y+1),mul_assoc,← Nat.factorial_succ,ih,
      show y+1+t = y+t.succ by omega]

theorem rise_choose (y t : ℕ) :
    rise y t = (y+t).choose t * t.factorial := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos y)
  rw [rise_factorial]
  simpa using (Nat.choose_mul_factorial_mul_factorial (show t ≤ y+t by omega)).symm

def diff (l : ℕ) (p : ℕ → ℚ) (y : ℕ) := (rise y l : ℚ) * p (y+l)

def direct (rate : ℚ) (n : ℕ) (p : ℕ → ℚ) (y : ℕ) :=
  ∑ r ∈ range (n+1), (n.choose r : ℚ) * rate^r * diff r p y

theorem direct_zero (rate : ℚ) (p : ℕ → ℚ) (y : ℕ) :
    direct rate 0 p y = p y := by simp [direct,diff,rise]

theorem direct_step (rate : ℚ) (n : ℕ) (p : ℕ → ℚ) (y : ℕ) :
    direct rate (n+1) p y =
      direct rate n p y + rate * (y+1 : ℚ) * direct rate n p (y+1) := by
  let F := fun r => rate^r * diff r p y
  have step (r : ℕ) : F (r+1) = rate * (y+1 : ℚ) * (rate^r * diff r p (y+1)) := by
    simp only [F,diff,rise,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,
      show y+(r+1) = y+1+r by omega]
    ring
  have split (r : ℕ) : ((n+1).choose (r+1) : ℚ) * F (r+1) =
      (n.choose (r+1) : ℚ) * F (r+1) + (n.choose r : ℚ) * F (r+1) := by
    rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,add_comm]
  simp only [direct,mul_assoc]
  change (∑ r ∈ range (n+1+1), ((n+1).choose r : ℚ) * F r) =
    (∑ r ∈ range (n+1), (n.choose r : ℚ) * F r) + _
  have ext : (∑ r ∈ range (n+1), (n.choose r : ℚ) * F r) =
      ∑ r ∈ range (n+1+1), (n.choose r : ℚ) * F r := by
    rw [sum_range_succ _ (n+1),Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
    simp
  rw [ext,sum_range_succ',sum_range_succ' (fun r => (n.choose r : ℚ) * F r) (n+1)]
  simp only [split,sum_add_distrib,(show ∀ k : ℕ, k.choose 0 = 1 by simp),Nat.cast_one,one_mul]
  rw [add_right_comm _ _ (F 0)]
  congr 1
  simp only [step,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

def mix (rate : ℚ) (a : ℕ) (w : ℕ → ℚ) (p : ℕ → ℕ → ℚ) (y : ℕ) :=
  ∑ i ∈ range (a+1), w i * direct rate (a-i) (p i) y

theorem contract (rate : ℚ) (a l y : ℕ) (w : ℕ → ℚ) (p : ℕ → ℕ → ℚ) :
    diff l (mix rate a w p) y =
      ∑ i ∈ range (a+1), ∑ r ∈ range (a-i+1),
        w i * ((a-i).choose r : ℚ) * rate^r *
        ((y+(l+r)).choose (l+r) : ℚ) * (l+r).factorial * p i (y+(l+r)) := by
  simp only [diff,mix,direct,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  have h : ((y+(l+r)).choose (l+r) : ℚ) * (l+r).factorial =
      (rise y l : ℚ) * rise (y+l) r := by
    exact_mod_cast (rise_choose y (l+r)).symm.trans (rise_add y l r)
  rw [add_assoc y l r]
  rw [mul_assoc _ ((y+(l+r)).choose (l+r) : ℚ) ((l+r).factorial : ℚ),h]
  ring

/-- If the final load fits, every coefficient read by this slot fits
already at the opened count, even though the derivatives lower degree. -/
theorem slot_bound {a H j l y : ℕ} (returns : l ≤ j) (fits : a+j+y ≤ H)
    {u v : ℕ → ℚ} (bound : ∀ h, a+h ≤ H → u h ≤ v h) :
    diff l u y ≤ diff l v y := by
  exact mul_le_mul_of_nonneg_left (bound (y+l) (by omega)) (Nat.cast_nonneg _)

#print axioms slot_bound
#print axioms direct_step
#print axioms contract
end
end Uniform2754.CarrierDerivative

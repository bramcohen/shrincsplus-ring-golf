import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric control of the multiplicities at a hidden parent.
Each copy chooses left, right, or both. The first copy has unit
weight and every further copy has weight q. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def hiddenMass (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | a+1, 0 => q^a
  | 0, b+1 => q^b
  | a+1, b+1 =>
    (if a = 0 ∧ b = 0 then 1 else 0) +
      q * (hiddenMass q a (b+1) + hiddenMass q (a+1) b + hiddenMass q a b)
termination_by a b => a+b

private theorem left_only (q : ℝ) (n : ℕ) : hiddenMass q (n+1) 0 = q^n := by rw [hiddenMass]
private theorem right_only (q : ℝ) (n : ℕ) : hiddenMass q 0 (n+1) = q^n := by rw [hiddenMass]

variable {q r : ℝ}

private theorem boundary (hq : 0 ≤ q) (hr : 2*q ≤ r) (n : ℕ)
    {x : ℝ} (hx : x ≤ (1+2*q)*r^n) :
    q * (q^(n+1) + x + q^n) ≤ (1+2*q)*r^(n+1) := by
  have h := pow_le_pow_left₀ hq (show q ≤ r by linarith) n
  calc
    _ ≤ q * (r^n*q + (1+2*q)*r^n + r^n) := by
      rw [pow_succ]
      gcongr
    _ = (q*(2+3*q))*r^n := by ring
    _ ≤ ((1+2*q)*r)*r^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      nlinarith
    _ = _ := by ring

theorem hiddenMass_bound (hq : 0 ≤ q) (hr : 2*q ≤ r) (hs : q*(2*r+1) ≤ r^2)
    (a b : ℕ) : hiddenMass q (a+1) (b+1) ≤ (1+2*q)*r^(a+b) := by
  have hr0 : 0 ≤ r := by linarith
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp [hiddenMass]; linarith
    | succ b ih =>
      simp only [Nat.zero_add] at ih ⊢
      rw [hiddenMass,if_neg (by simp),zero_add,right_only,right_only]
      exact boundary hq hr b ih
  | succ a ia =>
    induction b with
    | zero =>
      rw [hiddenMass,if_neg (by simp),zero_add,left_only,
        left_only,add_comm (hiddenMass _ _ _) _,Nat.add_zero]
      exact boundary hq hr a (by simpa using ia 0)
    | succ b ib =>
      rw [hiddenMass,if_neg (by simp),zero_add]
      calc
        _ ≤ q * ((1+2*q)*r^(a+(b+1)) + (1+2*q)*r^(a+1+b) + (1+2*q)*r^(a+b)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ia _) ib) (ia _)) hq
        _ = (1+2*q)*r^(a+b)*(q*(2*r+1)) := by ring
        _ ≤ (1+2*q)*r^(a+b)*r^2 := by gcongr
        _ = _ := by ring

#print axioms hiddenMass_bound
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! The coefficients for exactly m+1 labelled hidden copies are
obtained by conditioning on the first copy. Their geometric sum is
bounded uniformly in the multiplicity cutoff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def forkWays : ℕ → ℕ → ℕ → ℕ
  | _, 0, 0 => 0
  | m, a+1, 0 => if a = m then 1 else 0
  | m, 0, b+1 => if b = m then 1 else 0
  | 0, a+1, b+1 => if a = 0 ∧ b = 0 then 1 else 0
  | m+1, a+1, b+1 =>
      forkWays m a (b+1) + forkWays m (a+1) b + forkWays m a b
termination_by m _ _ => m

def partialMass (q : ℝ) (M a b : ℕ) : ℝ :=
  ∑ m ∈ range M, q^m * (forkWays m a b : ℝ)

theorem partial_step (q : ℝ) (M a b : ℕ) :
    partialMass q (M+1) (a+1) (b+1) =
      (if a = 0 ∧ b = 0 then 1 else 0) +
        q * (partialMass q M a (b+1) + partialMass q M (a+1) b + partialMass q M a b) := by
  unfold partialMass
  rw [sum_range_succ',add_comm]
  simp only [forkWays,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,pow_zero,one_mul,
    Nat.cast_add,pow_succ',mul_add,mul_sum,sum_add_distrib,mul_assoc]

theorem partial_le {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) :
    partialMass q M a b ≤ hiddenMass q a b := by
  induction M generalizing a b with
  | zero =>
    simp only [partialMass,range_zero,sum_empty]
    induction a generalizing b with
    | zero =>
      cases b <;> rw [hiddenMass]
      positivity
    | succ a ia =>
      induction b with
      | zero => rw [hiddenMass]; positivity
      | succ b ib =>
        rw [hiddenMass]
        exact add_nonneg (by split <;> norm_num)
          (mul_nonneg hq (add_nonneg (add_nonneg (ia _) ib) (ia _)))
  | succ M ih =>
    cases a <;> cases b
    · simp [partialMass,hiddenMass,forkWays]
    · simp [partialMass,hiddenMass,forkWays,mul_ite]
      split <;> first | exact le_rfl | positivity
    · simp [partialMass,hiddenMass,forkWays,mul_ite]
      split <;> first | exact le_rfl | positivity
    · rw [partial_step,hiddenMass]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (ih _ _) (ih _ _)) (ih _ _)) hq)

theorem partial_bound {q r : ℝ} (hq : 0 ≤ q) (hr : 2*q ≤ r) (hs : q*(2*r+1) ≤ r^2)
    (M a b : ℕ) : partialMass q M (a+1) (b+1) ≤ (1+2*q)*r^(a+b) :=
  (partial_le hq M _ _).trans (hiddenMass_bound hq hr hs a b)

def radius (q : ℝ) := q + Real.sqrt (q+q^2)

theorem radius_spec {q : ℝ} (hq : 0 ≤ q) :
    2*q ≤ radius q ∧ q*(2*radius q+1) = radius q^2 := by
  unfold radius
  have h := Real.sq_sqrt (show 0 ≤ q+q^2 by positivity)
  have := Real.sqrt_nonneg (q+q^2)
  constructor <;> nlinarith

theorem radius_bound {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) :
    partialMass q M (a+1) (b+1) ≤ (1+2*q)*(radius q)^(a+b) :=
  partial_bound hq (radius_spec hq).1 (radius_spec hq).2.le M a b

#print axioms radius_bound
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

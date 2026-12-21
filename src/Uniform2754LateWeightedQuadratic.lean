import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic needs only endpoint tests and a discrete minimum witness. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

structure Quad where
  a : ℚ
  b : ℚ
  c : ℚ

namespace Quad

def eval (q : Quad) (x : ℚ) := q.a + x*(q.b + x*q.c)

abbrev Check (q : Quad) (n i : ℕ) : Prop :=
  0 ≤ q.eval 0 ∧ 0 ≤ q.eval n ∧
    (0 < q.c → 0 ≤ q.eval i ∧ (i ≠ 0 → q.b + (2*i-1)*q.c ≤ 0) ∧
      (i < n → 0 ≤ q.b + (2*i+1)*q.c))

theorem diff (q : Quad) (x y : ℚ) :
    q.eval x - q.eval y = (x-y)*(q.b+(x+y)*q.c) := by
  unfold eval
  ring

theorem sound (q : Quad) (n i : ℕ) (h : q.Check n i) (x : ℕ) (hx : x ≤ n) :
    0 ≤ q.eval x := by
  obtain ⟨lo,hi,mid⟩ := h
  by_cases hc : 0 < q.c
  · obtain ⟨val,left,right⟩ := mid hc
    refine val.trans (sub_nonneg.mp ?_)
    rw [diff]
    rcases lt_trichotomy x i with l|e|r
    · have le : (x:ℚ)+1 ≤ i := by exact_mod_cast l
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith :
          (x:ℚ)+i ≤ 2*i-1) hc.le) _) (left (by omega)))
    · simp [e]
    · have le : (i:ℚ)+1 ≤ x := by exact_mod_cast r
      refine mul_nonneg (by linarith) ((right (by omega)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right (by linarith : 2*(i:ℚ)+1 ≤ x+i) hc.le]
  · have nn : (0:ℚ) ≤ x := by positivity
    have le : (x:ℚ) ≤ n := by exact_mod_cast hx
    by_cases s : 0 ≤ q.b + x*q.c
    · refine lo.trans (sub_nonneg.mp ?_)
      rw [diff,sub_zero,add_zero]
      exact mul_nonneg nn s
    · refine hi.trans (sub_nonneg.mp ?_)
      rw [diff]
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
      linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ n by positivity) (le_of_not_gt hc)]

end Quad

def lower (x d : ℚ) := 1 + x*d + x*(x-1)/2*d^2

theorem lower_le (d : ℚ) (hd : 0 ≤ d) (x : ℕ) :
    lower x d ≤ (1+d)^x := by
  induction x with
  | zero => simp [lower]
  | succ x ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    unfold lower
    push_cast
    have nn : 0 ≤ (x:ℚ)*(x-1) := by
      cases x with
      | zero => simp
      | succ n => push_cast; rw [add_sub_cancel_right]; positivity
    linarith only [mul_nonneg nn (show 0 ≤ d^3 by positivity)]

#print axioms Quad.sound
#print axioms lower_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

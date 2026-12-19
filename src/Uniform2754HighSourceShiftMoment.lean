import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 1800000

def factor (b c i j : ℕ) := b.descFactorial i * c.descFactorial j

theorem stepB {b c h : ℕ} (cap : b+c≤h) (i j : ℕ) :
    factor b c (i+1) j ≤ (h-(i+j))*factor b c i j := by
  unfold factor
  rw [Nat.descFactorial_succ,mul_assoc]
  by_cases e : c<j
  · simp [Nat.descFactorial_of_lt e]
  exact Nat.mul_le_mul_right _ (by omega)

theorem stepC {b c h : ℕ} (cap : b+c≤h) (i j : ℕ) :
    factor b c i (j+1) ≤ (h-(i+j))*factor b c i j := by
  simpa only [factor,mul_comm (c.descFactorial _),add_comm j i] using
    stepB (c:=b) (b:=c) (h:=h) (by omega) j i

structure Entry where
  b : ℕ
  c : ℕ
  w : ℚ

def grid (s : Finset Entry) (i j : ℕ) :=
  ∑ a ∈ s, a.w * factor a.b a.c i j

variable {s : Finset Entry} {h : ℕ}
def fits (s : Finset Entry) (h : ℕ) := ∀ a ∈ s, 0≤a.w ∧ a.b+a.c≤h

theorem gridStep (u : fits s h) (i j : ℕ) :
    grid s (i+1) j ≤ ((h-(i+j) : ℕ):ℚ) * grid s i j ∧
    grid s i (j+1) ≤ ((h-(i+j) : ℕ):ℚ) * grid s i j := by
  unfold grid
  rw [mul_sum]
  constructor <;> apply sum_le_sum <;> intro a e <;>
    rw [mul_left_comm] <;> apply mul_le_mul_of_nonneg_left _ (u a e).1
  · exact_mod_cast stepB (u a e).2 i j
  exact_mod_cast stepC (u a e).2 i j

theorem compress (u : fits s h) (i j : ℕ) :
    grid s (i+1) (j+1) ≤ ((h-(i+j+1):ℕ):ℚ) *
      min (grid s i (j+1)) (grid s (i+1) j) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · simpa only [←Nat.add_assoc] using (gridStep u i (j+1)).1
  simpa only [Nat.add_right_comm i 1 j] using (gridStep u (i+1) j).2
#print axioms compress
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint

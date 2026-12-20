import Uniform2754ChainWarmProofTraceShadowBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-!
UNTESTED draft (not built by the author).

Product rule for falling factorials with nonnegative coefficients,
`(x)_a (x)_b = sum_{l <= a} C(a,l) C(b,l) l! (x)_(a+b-l)`.

Consumer: the formal-q run of the shadow stream machine in the basis `(q)_t`.  There a weight
`p^q (q)_t K` meets the arrival factor `C(q-s, j)` with `t >= s`; writing `(q)_t = (q)_s (q-s)_(t-s)`
the product `(q-s)_(t-s) (q-s)_j` must be re-expanded in the same basis, and the coefficients stay
natural numbers, so `K >= 0` stays visible.

* `fall_mul`: the identity for `Nat.descFactorial` (all `q`, `a`, `b`).
* `fallQ_mul`: the same identity for the rational falling factorial `fallQ x n = prod_{i<n} (x - i)`.
-/

namespace WarmCore.Intake.Shadow

/-- Falling factorial over `Q`. -/
def fallQ (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => fallQ x n * (x - n)

theorem fallQ_zero (x : ℚ) : fallQ x 0 = 1 := rfl

theorem fallQ_succ (x : ℚ) (n : ℕ) : fallQ x (n + 1) = fallQ x n * (x - n) := rfl

theorem fallQ_cast (q n : ℕ) : fallQ (q : ℚ) n = (q.descFactorial n : ℚ) := by
  induction n with
  | zero => simp [fallQ_zero]
  | succ n ih =>
    rw [fallQ_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt n q with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · have h0 : q.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      rw [h0]; simp

/-- Coefficient `C(a,l) C(b,l) l!` of the product rule. -/
def pw (a b l : ℕ) : ℚ := (a.choose l : ℚ) * (b.choose l : ℚ) * (l.factorial : ℚ)

theorem choose_shift (a m : ℕ) :
    (a.choose (m + 1) : ℚ) * ((m : ℚ) + 1) = (a.choose m : ℚ) * ((a : ℚ) - m) := by
  rcases le_or_gt m a with h | h
  · have h1 := Nat.choose_succ_right_eq a m
    have h3 : ((a.choose (m + 1) * (m + 1) : ℕ) : ℚ) = ((a.choose m * (a - m) : ℕ) : ℚ) := by
      rw [h1]
    push_cast [Nat.cast_sub h] at h3
    exact h3
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem pw_succ_left (a b m : ℕ) :
    (a.choose (m + 1) : ℚ) * (b.choose m : ℚ) * ((m + 1).factorial : ℚ)
      = pw a b m * ((a : ℚ) - m) := by
  have h' := choose_shift a m
  have hf : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    push_cast [Nat.factorial_succ] <;> ring
  unfold pw
  rw [hf]
  linear_combination ((b.choose m : ℚ) * (m.factorial : ℚ)) * h'

theorem pw_succ_right (a b m : ℕ) :
    pw a (b + 1) (m + 1) = pw a b m * ((a : ℚ) - m) + pw a b (m + 1) := by
  have h1 := pw_succ_left a b m
  unfold pw
  rw [Nat.choose_succ_succ' b m]
  push_cast at h1 ⊢
  unfold pw at h1
  linear_combination h1

theorem fallQ_mul (x : ℚ) (a b : ℕ) :
    fallQ x a * fallQ x b
      = ∑ l ∈ Finset.range (a + 1), pw a b l * fallQ x (a + b - l) := by
  induction b with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [pw, fallQ_zero]
  | succ b ih =>
    have hL : fallQ x a * fallQ x (b + 1)
        = ∑ l ∈ Finset.range (a + 1), (pw a b l * fallQ x (a + b + 1 - l)
            + pw a b l * ((a : ℚ) - l) * fallQ x (a + b - l)) := by
      rw [fallQ_succ, ← mul_assoc, ih, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l ≤ a := by have := Finset.mem_range.mp hl; omega
      have e1 : a + b + 1 - l = (a + b - l) + 1 := by omega
      have e2 : ((a + b - l : ℕ) : ℚ) = (a : ℚ) + b - l := by
        have h : l ≤ a + b := by omega
        rw [Nat.cast_sub h, Nat.cast_add]
      rw [e1, fallQ_succ, e2]
      ring
    have hR : ∑ l ∈ Finset.range (a + 1), pw a (b + 1) l * fallQ x (a + (b + 1) - l)
        = (∑ m ∈ Finset.range a,
            (pw a b m * ((a : ℚ) - m) + pw a b (m + 1)) * fallQ x (a + b - m))
          + fallQ x (a + b + 1) := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro m _
        rw [pw_succ_right]
        have e : a + (b + 1) - (m + 1) = a + b - m := by omega
        rw [e]
      · have e : a + (b + 1) - 0 = a + b + 1 := by omega
        rw [e]
        simp [pw]
    have hS1 : ∑ l ∈ Finset.range (a + 1), pw a b l * fallQ x (a + b + 1 - l)
        = (∑ m ∈ Finset.range a, pw a b (m + 1) * fallQ x (a + b - m))
          + fallQ x (a + b + 1) := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro m _
        have e : a + b + 1 - (m + 1) = a + b - m := by omega
        rw [e]
      · simp [pw]
    have hS2 : ∑ l ∈ Finset.range (a + 1), pw a b l * ((a : ℚ) - l) * fallQ x (a + b - l)
        = ∑ m ∈ Finset.range a, pw a b m * ((a : ℚ) - m) * fallQ x (a + b - m) := by
      rw [Finset.sum_range_succ]
      simp
    have hsplit : ∑ m ∈ Finset.range a,
          (pw a b m * ((a : ℚ) - m) + pw a b (m + 1)) * fallQ x (a + b - m)
        = (∑ m ∈ Finset.range a, pw a b (m + 1) * fallQ x (a + b - m))
          + ∑ m ∈ Finset.range a, pw a b m * ((a : ℚ) - m) * fallQ x (a + b - m) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hL, Finset.sum_add_distrib, hS1, hS2, hR, hsplit]
    ring

#print axioms fallQ_mul

theorem fall_mul (q a b : ℕ) :
    q.descFactorial a * q.descFactorial b
      = ∑ l ∈ Finset.range (a + 1),
          (a.choose l * b.choose l * l.factorial) * q.descFactorial (a + b - l) := by
  have h := fallQ_mul (q : ℚ) a b
  simp only [fallQ_cast, pw] at h
  exact_mod_cast h

#print axioms fall_mul

end WarmCore.Intake.Shadow

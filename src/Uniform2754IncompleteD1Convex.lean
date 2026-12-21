import Uniform2754IncompleteD1Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Uniform2754.D1.Fresh

def draw (k a q : ℕ) : ℚ := (q-k).descFactorial a

theorem drawMono (k a : ℕ) : Monotone (draw k a) := by
  intro q r h
  unfold draw
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast Nat.sub_le_sub_right (Nat.sub_le_sub_right h k) a)
      ih (by positivity) (by positivity)

theorem drawStep (k a q : ℕ) (h : k ≤ q) :
    draw k (a+1) (q+1) - draw k (a+1) q = ((a:ℚ)+1) * draw k a q := by
  unfold draw
  rw [show q+1-k = (q-k)+1 by omega,Nat.succ_descFactorial_succ,
    Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,←sub_mul]
  by_cases le : a ≤ q-k
  · rw [Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q-k < a)]
    simp

def rising (f : ℕ → ℚ) (k : ℕ) :=
  ∀ i j, k ≤ i → i ≤ j → f (i+1) - f i ≤ f (j+1) - f j

theorem drawRising (k a : ℕ) : rising (draw k a) k := by
  intro i j hi hj
  cases a with
  | zero => simp [draw]
  | succ a =>
    rw [drawStep k a i hi,drawStep k a j (hi.trans hj)]
    exact mul_le_mul_of_nonneg_left (drawMono k a hj) (by positivity)

theorem rising.chord {f : ℕ → ℚ} {k l q r : ℕ} (h : rising f k)
    (hk : k ≤ l) (hl : l ≤ q) (hr : q ≤ r) :
    ((r:ℚ)-l) * f q ≤ ((r:ℚ)-q) * f l + ((q:ℚ)-l) * f r := by
  let slope := f (q+1) - f q
  have left : f q - f l ≤ ((q:ℚ)-l) * slope := by
    induction hl using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      have inc : f (i+1) - f i ≤ slope := h i q hk (by omega)
      specialize ih (by omega)
      rw [Nat.cast_succ] at ih
      linarith
  have right : ((r:ℚ)-q) * slope ≤ f r - f q := by
    induction hr with
    | refl => simp
    | @step i hi ih =>
      have inc : slope ≤ f (i+1) - f i := h q i (hk.trans hl) hi
      rw [Nat.cast_succ]
      linarith
  have a := mul_le_mul_of_nonneg_left left
    (sub_nonneg.mpr (show (q:ℚ) ≤ r by exact_mod_cast hr))
  have b := mul_le_mul_of_nonneg_left right
    (sub_nonneg.mpr (show (l:ℚ) ≤ q by exact_mod_cast hl))
  linarith

#print axioms rising.chord
#print axioms drawRising
end Uniform2754.D1.Fresh

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Uniform2754.D1.Fresh
section
section
/-- The part of a history weight depending on the population size during a
run in which the consumed count only increases. -/
def basis (u : ℚ) (q c : ℕ) := ((u-1)/u)^q * (q.descFactorial c : ℚ)

theorem seed (u : ℚ) (hu : 1 < u) (q k : ℕ) :
    (q.choose k : ℚ) * (1/u)^k * ((u-1)/u)^(q-k) =
      basis u q k * (1 / ((k.factorial : ℚ) * (u-1)^k)) := by
  unfold basis
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  by_cases h : k ≤ q
  · have pos : 0 < u := lt_trans zero_lt_one hu
    have sub : 0 < u-1 := sub_pos.mpr hu
    have fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show ((u-1)/u)^q = ((u-1)/u)^k * ((u-1)/u)^(q-k) by
      rw [←pow_add,Nat.add_sub_of_le h],div_pow,div_pow (u-1) u k]
    field_simp
    rw [one_pow,mul_one]
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem extend (u : ℚ) (q c a : ℕ) :
    basis u q c * ((q-c).descFactorial a : ℚ) = basis u q (c+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,←Nat.add_assoc,mul_comm (((q-c-a : ℕ)) : ℚ),
      ←mul_assoc,ih,Nat.sub_sub]
    unfold basis
    rw [Nat.descFactorial_succ,Nat.cast_mul]
    ring

theorem reset (u : ℚ) (q c k : ℕ) (hk : k ≤ c) :
    basis u q c = basis u q k * ((q-k).descFactorial (c-k) : ℚ) := by
  rw [extend,Nat.add_sub_of_le hk]

#print axioms seed
#print axioms reset
end

/-- Ratio of available ordered draws, relative to a common population. -/
def ratio (q Q k c : ℕ) : ℚ :=
  ((q-k).descFactorial (c-k) : ℚ) / (Q-k).descFactorial (c-k)

theorem ratio_apply (q Q k c : ℕ) (h : c ≤ Q) :
    ratio q Q k c * ((Q-k).descFactorial (c-k) : ℚ) =
      ((q-k).descFactorial (c-k) : ℚ) := by
  have pos : (0:ℚ) < (Q-k).descFactorial (c-k) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right h k)
  exact div_mul_cancel₀ _ pos.ne'

theorem ratio_extend (q Q k c a : ℕ) (hk : k ≤ c) (hc : c+a ≤ Q) :
    ratio q Q k (c+a) * ((Q-c).descFactorial a : ℚ) =
      ratio q Q k c * ((q-c).descFactorial a : ℚ) := by
  have pos : (0:ℚ) < (Q-k).descFactorial (c-k) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : c-k ≤ Q-k)
  have split (n : ℕ) :
      ((n-k).descFactorial (c-k) : ℚ) * ((n-c).descFactorial a : ℚ) =
        ((n-k).descFactorial (c+a-k) : ℚ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.descFactorial_succ,Nat.cast_mul,mul_comm (((n-c-a : ℕ)) : ℚ),←mul_assoc,
        ih (by omega),show c+a.succ-k = (c+a-k)+1 by omega,Nat.descFactorial_succ,
        Nat.cast_mul,show n-c-a = n-k-(c+a-k) by omega,mul_comm]
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc,mul_comm (((Q-c).descFactorial a : ℚ)),split,ratio_apply _ _ _ _ hc,
      mul_right_comm _ _ (((Q-k).descFactorial (c-k) : ℚ)),ratio_apply _ _ _ _ (by omega),split]

theorem transfer (u : ℚ) (q Q k c : ℕ) (hk : k ≤ c) (hc : c ≤ Q) :
    basis u q k * ratio q Q k c * ((Q-k).descFactorial (c-k) : ℚ) = basis u q c := by
  rw [mul_assoc,ratio_apply _ _ _ _ hc,←reset _ _ _ _ hk]

#print axioms ratio_extend
#print axioms transfer
end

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

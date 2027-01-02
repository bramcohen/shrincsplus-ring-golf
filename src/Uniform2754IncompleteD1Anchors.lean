import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Uniform2754.D1.Fresh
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
end
section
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
end
section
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
end
section
open Finset

structure Shape (c : ℕ) (f : ℕ → ℚ) : Prop where
  mono : Monotone f
  convex : rising f c

variable {c k : ℕ} {f g : ℕ → ℚ}

theorem drawShape (a : ℕ) (hk : k ≤ c) : Shape c (draw k a) :=
  ⟨drawMono k a,fun i j hi hj => drawRising k a i j (hk.trans hi) hj⟩

theorem Shape.const (c : ℕ) (b : ℚ) : Shape c (fun _ => b) :=
  ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩

theorem Shape.scale (h : Shape c f) {b : ℚ} (nn : 0 ≤ b) :
    Shape c (fun q => b * f q) := by
  refine ⟨fun _ _ le => mul_le_mul_of_nonneg_left (h.mono le) nn,?_⟩
  intro i j hi hj
  simp only [←mul_sub]
  exact mul_le_mul_of_nonneg_left (h.convex i j hi hj) nn

theorem Shape.sum {I : Type} (s : Finset I) (v : I → ℕ → ℚ)
    (hv : ∀ i ∈ s, Shape c (v i)) : Shape c (fun q => ∑ i ∈ s, v i q) := by
  refine ⟨fun _ _ le => sum_le_sum (fun i hi => (hv i hi).mono le),?_⟩
  intro l r hl hr
  rw [←sum_sub_distrib,←sum_sub_distrib]
  exact sum_le_sum fun i hi => (hv i hi).convex l r hl hr

def interpolate (l q r : ℕ) (L R : ℚ) :=
  (((r:ℚ)-q)*L + ((q:ℚ)-l)*R) / ((r:ℚ)-l)

def envelope (c l q r : ℕ) (L R : ℚ) :=
  if c ≤ l ∧ l < r then interpolate l q r L R else R

theorem Shape.bound (h : Shape c f) {l q r : ℕ} (hl : l ≤ q) (hr : q ≤ r)
    {L R : ℚ} (low : c ≤ l → l < r → f l ≤ L) (high : f r ≤ R) :
    f q ≤ envelope c l q r L R := by
  unfold envelope
  split
  · rename_i ok
    apply (le_div_iff₀ (sub_pos.mpr (show (l:ℚ) < r by exact_mod_cast ok.2))).mpr
    rw [mul_comm]
    refine (h.convex.chord ok.1 hl hr).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (low ok.1 ok.2) (sub_nonneg.mpr (by exact_mod_cast hr)))
      (mul_le_mul_of_nonneg_left high (sub_nonneg.mpr (by exact_mod_cast hl)))
  exact (h.mono hr).trans high

theorem basisPos {u : ℚ} (hu : 1 < u) {q : ℕ} (le : c ≤ q) : 0 < basis u q c := by
  have pos : 0 < u := zero_lt_one.trans hu
  exact mul_pos (pow_pos (div_pos (sub_pos.mpr hu) pos) _)
    (by exact_mod_cast Nat.descFactorial_pos.mpr le)

theorem priceBetween {u : ℚ} (hu : 1 < u) (h : Shape c f)
    {l q r : ℕ} (hc : c ≤ q) (hl : l ≤ q) (hr : q ≤ r)
    {L R : ℚ} (low : c ≤ l → l < r → basis u l c * f l ≤ L)
    (high : basis u r c * f r ≤ R) :
    basis u q c * f q ≤ basis u q c *
      envelope c l q r (L / basis u l c) (R / basis u r c) := by
  apply mul_le_mul_of_nonneg_left _ (basisPos hu hc).le
  apply h.bound hl hr
  · intro cl lt
    rw [le_div_iff₀ (basisPos hu cl),mul_comm]
    exact low cl lt
  rw [le_div_iff₀ (basisPos hu (hc.trans hr)),mul_comm]
  exact high

theorem priceUpper {u : ℚ} (hu : 1 < u) (h : Shape c f)
    {q r : ℕ} (hc : c ≤ q) (hr : q ≤ r) {R : ℚ}
    (high : basis u r c * f r ≤ R) :
    basis u q c * f q ≤ basis u q c * (R / basis u r c) := by
  apply mul_le_mul_of_nonneg_left _ (basisPos hu hc).le
  refine (h.mono hr).trans ?_
  rw [le_div_iff₀ (basisPos hu (hc.trans hr)),mul_comm]
  exact high
end
end Uniform2754.D1.Fresh

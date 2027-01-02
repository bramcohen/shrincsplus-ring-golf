import Uniform2752NonceExposure

/-! A change of one table entry affects the source and destination buckets. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]

def mass (u : I → ℝ) (a : I → Y) (y : Y) :=
  ∑ i, if a i = y then u i else 0

def clipped (u w : I → ℝ) (a : I → Y) :=
  (∑ y, min cap (mass u a y) * min cap (mass w a y)) - ∑ i, u i * w i

theorem massChange (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (a b : I → Y) (j : I) (same : ∀ i, i ≠ j → a i = b i) (y : Y) :
    |min cap (mass u a y) - min cap (mass u b y)| ≤
      (if a j = y then u j else 0) + (if b j = y then u j else 0) := by
  have e : mass u a y - mass u b y =
      (if a j = y then u j else 0) - (if b j = y then u j else 0) := by
    unfold mass
    rw [← sum_sub_distrib]
    refine sum_eq_single j ?_ (by simp)
    intro i _ h
    rw [same i h, sub_self]
  have ha : 0 ≤ (if a j = y then u j else 0) := by split <;> simp [hu]
  have hb : 0 ≤ (if b j = y then u j else 0) := by split <;> simp [hu]
  rw [abs_le]
  by_cases haCap : cap ≤ mass u a y <;> by_cases hbCap : cap ≤ mass u b y <;>
    simp only [min_def, haCap, hbCap, if_true, if_false] <;>
    constructor <;> linarith

theorem clipChange (u w : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (a b : I → Y) (j : I) (same : ∀ i, i ≠ j → a i = b i) :
    |clipped u w a - clipped u w b| ≤ 2 * cap * (u j + w j) := by
  have hc : 0 ≤ cap := by unfold cap fee; positivity
  have nn (v : I → ℝ) (h : ∀ i, 0 ≤ v i) (c : I → Y) (y : Y) :
      0 ≤ min cap (mass v c y) := by
    apply le_min hc
    exact sum_nonneg fun i _ => by split <;> simp [h]
  have pw (y : Y) :
      |min cap (mass u a y) * min cap (mass w a y) -
       min cap (mass u b y) * min cap (mass w b y)| ≤
      ((if a j = y then u j else 0) + (if b j = y then u j else 0)) * cap +
      cap * ((if a j = y then w j else 0) + (if b j = y then w j else 0)) := by
    rw [show min cap (mass u a y) * min cap (mass w a y) -
          min cap (mass u b y) * min cap (mass w b y) =
          (min cap (mass u a y) - min cap (mass u b y)) * min cap (mass w a y) +
          min cap (mass u b y) * (min cap (mass w a y) - min cap (mass w b y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (nn w hw a y), abs_of_nonneg (nn u hu b y)]
    exact add_le_add
      (mul_le_mul (massChange u hu a b j same y) (min_le_left _ _) (nn w hw a y)
        ((abs_nonneg _).trans (massChange u hu a b j same y)))
      (mul_le_mul (min_le_left _ _) (massChange w hw a b j same y) (abs_nonneg _) hc)
  unfold clipped
  rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => pw y)).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_add_distrib]
  simp
  <;> exact le_of_eq (by ring)

#print axioms massChange
#print axioms clipChange
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

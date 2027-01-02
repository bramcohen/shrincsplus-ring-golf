import RetainTariffCeil2752
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! SourceLean2752.md. Positive denominator checks for dyadic
upper bounds, including nested changes of precision. -/
namespace SourceWalkArithmetic2752
set_option autoImplicit false

def up (n d : ℕ) := (n+d-1)/d

theorem up_le {n d k : ℕ} (hd : 0 < d) : up n d ≤ k ↔ n ≤ k*d := by
  exact RetainPacked2752.Products.ceil_le n d k hd

theorem covers (n d : ℕ) (hd : 0 < d) : n ≤ up n d*d :=
  (up_le hd).mp le_rfl

theorem nested (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    up (up n a) b = up n (b*a) := by
  have same (k : ℕ) : up (up n a) b ≤ k ↔ up n (b*a) ≤ k := by
    rw [up_le hb,up_le ha,up_le (Nat.mul_pos hb ha),Nat.mul_assoc]
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

structure Dyadic where
  mantissa : ℕ
  exponent : ℤ

namespace Dyadic
def num (x : Dyadic) := x.mantissa * 2^x.exponent.toNat
def den (x : Dyadic) := (2:ℕ)^(-x.exponent).toNat
def value (x : Dyadic) : ℚ := x.num / (x.den : ℚ)

theorem positive (x : Dyadic) : 0 < (x.den : ℚ) := by
  unfold den
  positivity

theorem nonneg (x : Dyadic) : 0 ≤ x.value :=
  div_nonneg (Nat.cast_nonneg _) (positive x).le

theorem check (a b : ℕ) (hb : 0 < b) (x : Dyadic) :
    (a : ℚ) / b ≤ x.value ↔ a*x.den ≤ x.num*b := by
  rw [value,div_le_div_iff₀ (by positivity) (positive x)]
  rw [← Nat.cast_mul,← Nat.cast_mul,Nat.cast_le]

theorem add (x y z : Dyadic)
    (ok : (x.num*y.den + y.num*x.den)*z.den ≤ z.num*(x.den*y.den)) :
    x.value + y.value ≤ z.value := by
  have dx := positive x
  have dy := positive y
  unfold value
  rw [div_add_div _ _ dx.ne' dy.ne',div_le_div_iff₀ (mul_pos dx dy) (positive z)]
  have h : (((x.num*y.den + y.num*x.den)*z.den : ℕ) : ℚ) ≤ ((z.num*(x.den*y.den) : ℕ) : ℚ) := Nat.cast_le.mpr ok
  push_cast at h
  convert h using 1 <;> ring

theorem mul (x y z : Dyadic)
    (ok : x.num*y.num*z.den ≤ z.num*(x.den*y.den)) :
    x.value * y.value ≤ z.value := by
  unfold value
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (positive x) (positive y)) (positive z)]
  exact_mod_cast ok

theorem rounded (x : Dyadic) : x.value ≤ (up x.num x.den : ℚ) := by
  rw [value,div_le_iff₀ (positive x)]
  have hd : 0 < x.den := by unfold den; positivity
  exact_mod_cast covers x.num x.den hd

#print axioms SourceWalkArithmetic2752.up_le
#print axioms SourceWalkArithmetic2752.covers
#print axioms SourceWalkArithmetic2752.nested
#print axioms positive
#print axioms nonneg
#print axioms check
#print axioms add
#print axioms mul
#print axioms rounded
end Dyadic
end SourceWalkArithmetic2752

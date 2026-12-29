import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

namespace Uniform2752.Retain
set_option autoImplicit false
set_option maxHeartbeats 1000000

def widthNumerator (u q r n e : ℕ) : ℕ :=
  q.choose r * (q-r).choose n * (q-r-n).choose e *
    u^(n+e) * (u-1)^(q-r-n-e) * (64/u)^q

theorem free_product (u v A B : ℚ) (hv : v ≠ 0) {F n e : ℕ} (h : n+e ≤ F) :
    v^F * (A*u^n/v^n) * (B*u^e/v^e) = A*B*u^(n+e)*v^(F-n-e) := by
  have eq : v^F = v^(F-n-e)*v^n*v^e := by
    rw [← pow_add, ← pow_add, show F-n-e+n+e=F by omega]
  calc
    _ = A*B*u^(n+e)*v^(F-n-e) * (v^n/v^n) * (v^e/v^e) := by
      rw [eq, pow_add u]
      ring
    _ = _ := by rw [div_self (pow_ne_zero n hv), div_self (pow_ne_zero e hv), mul_one, mul_one]

theorem width_product (u q r n e : ℕ) (hi : 1 < u) (hs : u*(64/u) = 64)
    (h : n+e ≤ q-r) :
    ((q.choose r : ℚ) * ((u-1:ℕ):ℚ)^(q-r) / (u:ℚ)^q) *
      (((q-r).choose n : ℚ) * (u:ℚ)^n / ((u-1:ℕ):ℚ)^n) *
      (((q-r-n).choose e : ℚ) * (u:ℚ)^e / ((u-1:ℕ):ℚ)^e) =
      (widthNumerator u q r n e : ℚ) / 64^q := by
  have hv : ((u-1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (by omega : u-1 ≠ 0)
  have hc : ((64/u:ℕ):ℚ) ≠ 0 := by
    have g : 64/u ≠ 0 := by intro he; rw [he, mul_zero] at hs; contradiction
    exact_mod_cast g
  have scale : (64:ℚ) = u * ((64/u:ℕ):ℚ) := by exact_mod_cast hs.symm
  unfold widthNumerator
  push_cast
  rw [scale, mul_pow, mul_div_mul_right _ _ (pow_ne_zero q hc)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  rw [mul_assoc, mul_assoc]
  have eq := free_product (u:ℚ) ((u-1:ℕ):ℚ) ((q-r).choose n) ((q-r-n).choose e) hv h
  rw [← mul_assoc _ _ (((q-r-n).choose e : ℚ) * (u:ℚ)^e / ((u-1:ℕ):ℚ)^e), eq]
  ring

end Uniform2752.Retain

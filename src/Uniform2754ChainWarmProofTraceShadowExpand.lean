import Uniform2754ChainWarmProofTraceShadowProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
UNTESTED draft (not built by the author). Build after `...TraceShadowProduct`.

Arrival step in the wider falling-factorial basis of the shadow stream machine.
A weight `p^q (q)_t K` with `t = s + d >= s` (`s` touched items, `d` extra index) meets the arrival
factor `C(q-s, j)`; the result stays in the basis `(q)_u` with natural-number coefficients:

`(q)_(s+d) * (C(q-s,j) * j!) = sum_{l <= d} C(d,l) C(j,l) l! (q)_(s+d+j-l)`.

Consumer: the one formal-q run (`K_t(sigma)` tables); with `d = 0` this is `fall_choose` again.
-/

namespace WarmCore.Intake.Shadow

theorem arrival_expand (q s d j : ℕ) :
    q.descFactorial (s + d) * ((q - s).choose j * j.factorial)
      = ∑ l ∈ Finset.range (d + 1),
          (d.choose l * j.choose l * l.factorial) * q.descFactorial (s + d + j - l) := by
  have h1 : (q - s).choose j * j.factorial = (q - s).descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  rw [fall_add q s d, h1, mul_assoc, fall_mul (q - s) d j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ d := by have := Finset.mem_range.mp hl; omega
  have e : s + d + j - l = s + (d + j - l) := by omega
  rw [e, fall_add q s (d + j - l)]
  ring

#print axioms arrival_expand

/-- A whole weight `sum_{d<n} K_d (q)_(s+d)` (`K_d` rational, nonnegative in use) meets the arrival
factor `C(q-s,j) * j!`; the result is again a sum of `(q)_u` terms with explicit natural-number
coefficients.  This is the one-step recurrence of the formal-q run. -/
theorem arrival_sum (q s j n : ℕ) (K : ℕ → ℚ) :
    (∑ d ∈ Finset.range n, K d * (q.descFactorial (s + d) : ℚ))
        * (((q - s).choose j * j.factorial : ℕ) : ℚ)
      = ∑ d ∈ Finset.range n, ∑ l ∈ Finset.range (d + 1),
          K d * ((d.choose l * j.choose l * l.factorial : ℕ) : ℚ)
            * (q.descFactorial (s + d + j - l) : ℚ) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc, ← Nat.cast_mul, arrival_expand q s d j, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  push_cast
  ring

#print axioms arrival_sum

end WarmCore.Intake.Shadow

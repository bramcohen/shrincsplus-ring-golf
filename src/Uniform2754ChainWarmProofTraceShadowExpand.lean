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

end WarmCore.Intake.Shadow

import Uniform2754ChainWarmProofTraceShadowBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!

Shadow (unrounded, unclipped, rational) form of one arrival step of the stream machine.
`foldAge` multiplies a state by `(a + b R)^(q-s)` (`s` touched items) and `sample` divides by
`a^(q-s)`.  Over `Q`:

* `expand_div`: `(a + b R)^n = a^n * sum_{m<=n} C(n,m) (b/a)^m R^m` for `a <> 0`
  (the coefficient of `R^m` after division by `a^n` is `C(n,m) (b/a)^m`).
* `step_weight`: a weight `p^q (q)_s K` times `C(q-s,m) rho^m` equals
  `p^q (q)_(s+m) (K rho^m / m!)`; so an arrival step keeps the form `p^q (q)_s K`, with the
  new `K` independent of `q`.
-/

namespace WarmCore.Intake.Shadow

theorem expand_div (a b R : ℚ) (ha : a ≠ 0) (n : ℕ) :
    (a + b * R) ^ n
      = a ^ n * ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * (b / a) ^ m * R ^ m := by
  have h : a + b * R = a * ((b / a) * R + 1) := by field_simp <;> ring
  rw [h, mul_pow, add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [one_pow, mul_one, mul_pow]
  ring

#print axioms expand_div

theorem step_weight (q s m : ℕ) (K ρ p : ℚ) :
    (p ^ q * (q.descFactorial s : ℚ) * K) * (((q - s).choose m : ℕ) : ℚ) * ρ ^ m
      = p ^ q * (q.descFactorial (s + m) : ℚ) * (K * ρ ^ m / (m.factorial : ℚ)) := by
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h : (q.descFactorial (s + m) : ℚ)
      = (q.descFactorial s : ℚ) * ((((q - s).choose m : ℕ) : ℚ) * (m.factorial : ℚ)) := by
    exact_mod_cast (fall_choose q s m).symm
  rw [h]
  field_simp

#print axioms step_weight

end WarmCore.Intake.Shadow

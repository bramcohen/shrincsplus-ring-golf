import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.Ring

/-!
Falling-factorial basis facts for the shadow form of the stream machine
(`TraceAgeIntake` `foldAge`, `TraceFlow` `start`, `sample`):
a state with `s` touched items among `q` and `m` new arrivals carries the factor
`(q)_s * C(q-s, m)`, which must be rewritten as `(q)_(s+m) / m!` so the q-dependence
stays inside the falling-factorial basis.

* `fall_add`: `(q)_(s+m) = (q)_s * (q-s)_m`.
* `fall_choose`: `(q)_s * (C(q-s,m) * m!) = (q)_(s+m)`.
* `root_shape`: the root weight `C(q,m) (u-1)^(q-m)` times `m! (u-1)^m` equals `(u-1)^q (q)_m`
  for `m <= q`, i.e. root weight `= p^q (q)_m / (m! (u-1)^m)` with `p = (u-1)/u`.
-/

namespace WarmCore.Intake.Shadow

theorem fall_add (q s m : ℕ) :
    q.descFactorial (s + m) = q.descFactorial s * (q - s).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ (q - s) m,
      Nat.sub_sub]
    ring

#print axioms fall_add

theorem fall_choose (q s m : ℕ) :
    q.descFactorial s * ((q - s).choose m * m.factorial) = q.descFactorial (s + m) := by
  rw [fall_add, Nat.descFactorial_eq_factorial_mul_choose (q - s) m]
  ring

#print axioms fall_choose

theorem root_shape (u q m : ℕ) (hm : m ≤ q) :
    ((q.choose m : ℚ) * ((u : ℚ) - 1) ^ (q - m)) * ((m.factorial : ℚ) * ((u : ℚ) - 1) ^ m)
      = ((u : ℚ) - 1) ^ q * (q.descFactorial m : ℚ) := by
  have h1 : (q.descFactorial m : ℚ) = (m.factorial : ℚ) * (q.choose m : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose q m
  have h2 : ((u : ℚ) - 1) ^ (q - m) * ((u : ℚ) - 1) ^ m = ((u : ℚ) - 1) ^ q := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [h1, ← h2]
  ring

#print axioms root_shape

end WarmCore.Intake.Shadow

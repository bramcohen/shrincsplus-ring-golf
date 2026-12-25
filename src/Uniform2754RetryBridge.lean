import RetryBudget25
import CompletenessUnion

/-! The bridge from an abstract retry loop to the `giveup` premise of
`Submission.completeness_of_sign_tail` (CHECKLIST section 3, completeness).  Free of any
candidate constant.

1. `envelope25`: `RetryBudget.envelope` composed with `perRequest25`: constants `a`, `b` with
   `a ≥ 1/120000`, `b - a ≤ b * D`, `a ≤ b ≤ 1`, and a table `f` with the start / stop /
   recurrence properties give `f (2^25) 26 ≤ 1/2^389`.
2. `ofReal_le_inv_pow`: the real bound `≤ 1/2^389` gives the `ENNReal` bound `1/2^384`.
3. `giveup_of_loop`: if the probability that the sign run gives up on `(sk, m)` is at most
   `f sk m (2^25) 26`, the premise `giveup` of `completeness_of_sign_tail` holds.

What is left for the real loop is the definition of `f` and its three properties. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option autoImplicit false

theorem envelope25 (f : ℕ → ℕ → ℚ) (a b : ℚ) (ha : 1/120000 ≤ a)
    (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ k, f 0 k ≤ 1) (stop : ∀ n, f n 0 ≤ 1)
    (recurrence : ∀ n k, f (n+1) (k+1) ≤ (1-b) * f n (k+1) + (b-a) * f n k) :
    f (2^25) 26 ≤ 1/2^389 :=
  (envelope f a b ha hb le unit start stop recurrence (2^25) 26).trans perRequest25

theorem ofReal_le_inv_pow389 {x : ℝ} (h : x ≤ 1/2^389) :
    ENNReal.ofReal x ≤ 1 / (2 : ENNReal) ^ 389 := by
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (1/2^389) := ENNReal.ofReal_le_ofReal h
    _ = 1 / (2 : ENNReal) ^ 389 := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow (by norm_num)]
        simp

theorem ofReal_le_inv_pow {x : ℝ} (h : x ≤ 1/2^389) :
    ENNReal.ofReal x ≤ 1 / (2 : ENNReal) ^ 384 :=
  (ofReal_le_inv_pow389 h).trans
    (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 1)

/-- The tail at its exact size `1/2^389`, for use where a key event is added to it (the bound
`1/2^384` of `ofReal_f_le` is too weak for that budget). -/
theorem ofReal_f_le389 (f : ℕ → ℕ → ℚ) (h : f (2^25) 26 ≤ 1/2^389) :
    ENNReal.ofReal ((f (2^25) 26 : ℚ) : ℝ) ≤ 1 / (2 : ENNReal) ^ 389 := by
  refine ofReal_le_inv_pow389 ?_
  have : ((f (2^25) 26 : ℚ) : ℝ) ≤ ((1/2^389 : ℚ) : ℝ) := by exact_mod_cast h
  simpa using this

theorem ofReal_f_le (f : ℕ → ℕ → ℚ) (h : f (2^25) 26 ≤ 1/2^389) :
    ENNReal.ofReal ((f (2^25) 26 : ℚ) : ℝ) ≤ 1 / (2 : ENNReal) ^ 384 := by
  refine ofReal_le_inv_pow ?_
  have : ((f (2^25) 26 : ℚ) : ℝ) ≤ ((1/2^389 : ℚ) : ℝ) := by exact_mod_cast h
  simpa using this

end
end Short2755.Primary.RootGame.RetryBudget

namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.RetryBudget
set_option autoImplicit false

/-- The `giveup` premise of `completeness_of_sign_tail` from an abstract loop: for each key and
message a table `f sk m` with the envelope properties bounds the probability that the sign run
has no output by its value at `(2^25, 26)`. -/
theorem giveup_of_loop (s : Submission) (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.output = none | withRandomOracle (s.run .sign (sk, m))] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ)) :
    ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.output = none | withRandomOracle (s.run .sign (sk, m))] ≤
        1 / (2 : ENNReal) ^ 384 := by
  intro sk m
  refine (loop sk m).trans (ofReal_f_le (f sk m) ?_)
  exact envelope25 (f sk m) a b ha hb le unit (start sk m) (stop sk m) (recurrence sk m)

/-- Completeness from the abstract loop, keygen and verification. -/
theorem completeness_of_loop (s : Submission)
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.output = none | withRandomOracle (s.run .sign (sk, m))] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ)) :
    s.Completeness :=
  s.completeness_of_sign_tail keygen verify_sign
    (giveup_of_loop s f a b ha hb le unit start stop recurrence loop)

end ShrincsGolf.Submission

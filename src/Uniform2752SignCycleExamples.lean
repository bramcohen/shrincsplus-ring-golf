import Mathlib.Tactic.NormNum
import Alias29Cycles
import SignRetryLimits

/-! Built in isolation before landing. Static signing cycle arithmetic at 2^25 search
attempts for the 2,752-byte candidate. Every numeral below is an explicit literal for
`norm_num`; nothing is evaluated by `decide`, `simp` or `rfl`. The constants are the values
that `Alias29.Cycles.fixed` already proves (attempt, attemptAux, once, onceAux). -/

set_option autoImplicit false

namespace Uniform2752.SignCycleExamples

/-- Named inputs of `Alias29.Cycles.sign` and the limit 2^36. -/
theorem sign_spare_27 (once onceAux attempt attemptAux fuel slots limit : Nat)
    (h_once : once = 491160) (h_onceAux : onceAux = 104772528)
    (h_attempt : attempt = 7431667) (h_attemptAux : attemptAux = 991986495)
    (h_fuel : fuel = 2 ^ 25) (h_slots : slots = 27) (h_limit : limit = 2 ^ 36) :
    130 * (once + fuel + slots * attempt) + onceAux + fuel * 120 + slots * attemptAux
        + 7293458873 = limit := by
  subst h_once h_onceAux h_attempt h_attemptAux h_fuel h_slots h_limit
  norm_num

/-- The same quantity as `Alias29.Cycles.sign`, 7.29 billion cycles below the limit. -/
theorem sign_lt_limit_27 :
    Alias29.Cycles.sign (2 ^ 25) 27 < 2 ^ 36 := by
  have h1 : Alias29.Cycles.attempt = 7431667 := by decide +kernel
  have h2 : Alias29.Cycles.attemptAux = 991986495 := by decide +kernel
  have h3 : Alias29.Cycles.once = 491160 := by decide +kernel
  have h4 : Alias29.Cycles.onceAux = 104772528 := by decide +kernel
  unfold Alias29.Cycles.sign
  rw [h1, h2, h3, h4]
  norm_num

/-- Slot window at 2^25: 30 slots fit without the cutoff model, 31 do not. -/
theorem sign_window (attempt attemptAux once onceAux : Nat)
    (h1 : attempt = 7431667) (h2 : attemptAux = 991986495)
    (h3 : once = 491160) (h4 : onceAux = 104772528) :
    130 * (once + 2 ^ 25 + 30 * attempt) + onceAux + 2 ^ 25 * 120 + 30 * attemptAux < 2 ^ 36 ∧
    2 ^ 36 ≤ 130 * (once + 2 ^ 25 + 31 * attempt) + onceAux + 2 ^ 25 * 120 + 31 * attemptAux := by
  subst h1 h2 h3 h4
  constructor <;> norm_num

/-- Cutoff model `capped` at 2^25 and 35 slots, with its spare cycles (14,851,172,969). -/
theorem capped_35_spare (cutoff oracle limit : Nat)
    (h_cut : cutoff = 94561149) (h_oracle : oracle = 130) (h_limit : limit = 2 ^ 36) :
    oracle * cutoff + (16 * cutoff + 104772528 + 130 * 2 ^ 25
      + 35 * (991986495 + 25000000) + 1000000) + 14851172969 = limit := by
  subst h_cut h_oracle h_limit
  norm_num

#print axioms sign_spare_27
#print axioms sign_lt_limit_27
#print axioms sign_window
#print axioms capped_35_spare
end Uniform2752.SignCycleExamples

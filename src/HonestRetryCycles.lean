import HonestRetryThresholds
import SignRetryLimits
import SignLoopTermination

/-! Section 3.7. Intersect the retry guarantees with the public uncapped
cycle allowance. A paid visit consumes both an attempt and a slot, so the
reference count uses the smaller counter. This tests the allowance alone.
An image still needs proofs of its running time and local rates. -/

namespace Alias29.SignRetry
open ShrincsGolf
set_option exponentiation.threshold 512

private theorem reference_window (t slots need : ℕ) (low : 24 ≤ need) :
    (25 ≤ t ∧ need ≤ slots) ∧ Cycles.sign (2^t) (min (2^t) slots) < CYCLE_LIMIT ↔
      need ≤ slots ∧ ((t = 25 ∧ slots ≤ 30) ∨ (t = 26 ∧ slots ≤ 26)) := by
  have big (ht : 27 ≤ t) (hk : need ≤ slots) :
      CYCLE_LIMIT ≤ Cycles.sign (2^t) (min (2^t) slots) := by
    have hn : (2:ℕ)^27 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    have hm : 24 ≤ min (2^t) slots := le_min (le_trans (by decide) hn) (low.trans hk)
    apply le_trans (b := Cycles.sign (2^27) 24) (by decide +kernel)
    unfold Cycles.sign
    gcongr
  by_cases ht : 25 ≤ t
  · by_cases high : 27 ≤ t
    · exact iff_of_false (fun h => (not_lt_of_ge (big high h.1.2)) h.2) (by omega)
    have small : t = 25 ∨ t = 26 := by omega
    rcases small with rfl | rfl
    · rw [(cycle_windows _).1]
      omega
    · rw [(cycle_windows _).2.1]
      omega
  · omega

open Alias29.U2752.SignLoop (reference reference_eq)

theorem reference_389 (form : RateForm) (t slots : ℕ)
    {finish : ℕ} (hf : finish ≤ Cycles.onceAux) :
    Guaranteed form (2^t) slots (1/2^389) ∧
      (reference finish).cycles (2^t) slots < CYCLE_LIMIT ↔
      (match form with | .absolute => 24 | .envelope => 26) ≤ slots ∧
      ((t = 25 ∧ slots ≤ 30) ∨ (t = 26 ∧ slots ≤ 26)) := by
  rw [reference_eq hf, guaranteed_389]
  exact reference_window _ _ _ (by cases form <;> decide)

theorem reference_395 (form : RateForm) (t slots : ℕ)
    {finish : ℕ} (hf : finish ≤ Cycles.onceAux) :
    Guaranteed form (2^t) slots (1/2^395) ∧
      (reference finish).cycles (2^t) slots < CYCLE_LIMIT ↔
      (match form with | .absolute => 25 | .envelope => 27) ≤ slots ∧
      ((t = 25 ∧ slots ≤ 30) ∨ (t = 26 ∧ slots ≤ 26)) := by
  rw [reference_eq hf, guaranteed_395]
  exact reference_window _ _ _ (by cases form <;> decide)

#print axioms reference_389
#print axioms reference_395
end Alias29.SignRetry

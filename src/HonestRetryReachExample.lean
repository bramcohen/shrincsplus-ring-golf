import HonestRetryReach

/-! A counterexample to requiring a single state-only invariant.
A rare draw fills one rejection slot. The transition at a full
history skips unconditionally, but no call sees that history. -/

namespace Alias29.SignRetry.ReachedExample
open scoped BigOperators
set_option autoImplicit false

abbrev Sample := Fin (10^10)

def visit : Visit ℕ Sample := fun _ _ used x =>
  if used < 25 then
    if x = 0 then .retry (used+1) else .issue
  else .skip used

theorem length {n k used : ℕ}
    (r : Reached visit (2^25) 25 0 n k used) : used + k = 25 := by
  apply r.spent id rfl
  intro i j a x
  unfold visit
  split_ifs <;> simp

theorem live {n k used : ℕ} (r : Reached visit (2^25) 25 0 (n+1) (k+1) used) :
    (𝔼 x, skipped (visit n k used x)) = 0 ∧
    (𝔼 x, retried (visit n k used x)) = 1/10^10 := by
  have h : used < 25 := by have := length r; omega
  have zero (x : Sample) : skipped (visit n k used x) = 0 := by
    rw [visit, if_pos h]
    split <;> rfl
  have one (x : Sample) : retried (visit n k used x) = if x = 0 then 1 else 0 := by
    rw [visit, if_pos h]
    split <;> rfl
  constructor
  · simp only [zero, Fintype.expect_const]
  · simp only [one, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton, Nat.cast_one,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem tail : failure visit (2^25) 25 0 ≤ 1/2^395 := by
  refine Reached.absolute ?_ ?_ le_rfl le_rfl
  · intro n k used r
    rw [(live r).1]
    norm_num
  · intro n k used r
    exact (live r).2.le

theorem no_invariant (safe : ℕ → Prop) (start : safe 0) :
    ¬ Valid visit safe (2^25) 25 .absolute := by
  intro v
  have full (j : ℕ) (hj : j ≤ 25) : safe j := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have next := v.next 0 (by decide) 0 (by decide) j (ih (by omega)) 0
      rw [visit, if_pos (show j < 25 from hj), if_pos rfl] at next
      exact next
  have rates := v.rates 0 (by decide) 0 (by decide) 25 (full 25 le_rfl)
  simp only [Rates, RateForm.holds, visit, lt_self_iff_false, if_false, issued, charged,
    Fintype.expect_const] at rates
  exact (by decide +kernel : ¬ (1 : ℚ) - 0 ≤ 1 - 1/120000) rates.1

#print axioms tail
#print axioms no_invariant
end Alias29.SignRetry.ReachedExample

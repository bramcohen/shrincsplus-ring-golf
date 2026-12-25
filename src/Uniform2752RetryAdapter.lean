import HonestRetryBound

/-! From the issue and retry probabilities of a frame to the default
`Valid` and the common stateful `failure_tail` in `HonestRetryBound`.

Write a for the issue probability and b for the combined issue and retry
probability. If a ≥ 1/120000 and the retry probability is at most 1/10^10,
then b − a ≤ 1/10^10 ≤ a * D ≤ b * D, as required by the envelope.

If only the skip and retry upper bounds are available, use
`Valid.of_absolute` with the same `retried` indicator. A skip bound of
1 − 1/120000 only supplies b ≥ 1/120000. The issue probability can be
smaller, as witnessed by `absolute_not_envelope` in `HonestRetryExample`. -/
namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (D)
set_option autoImplicit false
variable {S A : Type}

theorem charged_eq (d : Decision S) : charged d = issued d + retried d := by
  cases d <;> simp [charged, issued, retried]

theorem retried_nonneg (d : Decision S) : 0 ≤ retried d := by
  cases d <;> simp [retried]

variable [Fintype A]

/-- The rates of the default `Valid`, from the issue and retry probabilities of a frame. -/
theorem rates_of_issue_retry [Nonempty A] (visit : Visit S A) (n k : Nat) (s : S)
    (ha : 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : 𝔼 x, retried (visit n k s x) ≤ 1/10^10) : Rates visit n k s := by
  have e : (𝔼 x, charged (visit n k s x)) =
      (𝔼 x, issued (visit n k s x)) + 𝔼 x, retried (visit n k s x) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl (fun x _ => charged_eq _)
  have r0 : 0 ≤ 𝔼 x, retried (visit n k s x) :=
    Finset.expect_nonneg (fun x _ => retried_nonneg _)
  have hD : (D : ℚ) = 1/32768 := rfl
  unfold Rates RateForm.holds
  refine ⟨ha, ?_⟩
  rw [e, hD]
  generalize (𝔼 x, issued (visit n k s x)) = a at ha ⊢
  generalize (𝔼 x, retried (visit n k s x)) = r at hr r0 ⊢
  nlinarith

variable [Nonempty A]

/-- `Valid` from the issue and retry probabilities on the invariant. -/
theorem valid_of_issue_retry (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (ha : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 𝔼 x, retried (visit n k s x) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t) : Valid visit safe fuel slots :=
  ⟨fun n hn k hk s hs => rates_of_issue_retry visit n k s (ha n hn k hk s hs) (hr n hn k hk s hs),
    next⟩

/-- The retry tail `1/2^389` from the issue and retry probabilities. -/
theorem failure_tail_of_issue_retry (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (ha : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 𝔼 x, retried (visit n k s x) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t)
    (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 :=
  failure_tail (valid_of_issue_retry visit safe fuel slots ha hr next) hn hk s hs

#print axioms failure_tail_of_issue_retry
end Alias29.SignRetry

import HonestRetryBound

/-! One retry route: from the absolute rates of a frame to the contributor's `failure_tail`.

`HonestRetryBound.failure_tail` needs `Valid visit safe fuel slots`, whose `Rates` say, for every
state on the invariant and every counter below the fuel and slot limits: the probability `a`
of issuing is at least `1/120000`, and `b - a ≤ b * D` with `b` the probability of issuing or
retrying (spending a slot) and `D = 1/32768`.

A frame (one visit of the signing loop for one draw) issues, skips or retries.  If the issue
probability is at least `1/120000` and the retry probability is at most `1/10^10` (the pair of
the private `NewSparse`: skip mass at most `1 - 1/120000` is the same statement with the issue
mass as the complement of skip and retry), then `Rates` holds, because `b - a` is the retry
probability, `1/10^10 ≤ (1/120000)/32768 ≤ a * D ≤ b * D`.  Note the skip bound alone, `skip ≤
1 - 1/120000`, gives `a + retry ≥ 1/120000`, one step short of `a ≥ 1/120000`; the issue
probability itself is what this adapter takes. -/
namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (R D loss step perRequest25)
set_option autoImplicit false
variable {S A : Type}

def retried : Decision S → ℚ
  | .retry _ => 1
  | _ => 0

theorem charged_eq (d : Decision S) : charged d = issued d + retried d := by
  cases d <;> simp [charged, issued, retried]

theorem retried_nonneg (d : Decision S) : 0 ≤ retried d := by
  cases d <;> simp [retried]

variable [Fintype A] [Nonempty A]

/-- The rates of the contributor's `Valid`, from the issue and retry probabilities of a frame. -/
theorem rates_of_issue_retry (visit : Visit S A) (n k : Nat) (s : S)
    (ha : 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : 𝔼 x, retried (visit n k s x) ≤ 1/10^10) : Rates visit n k s := by
  have e : (𝔼 x, charged (visit n k s x)) =
      (𝔼 x, issued (visit n k s x)) + 𝔼 x, retried (visit n k s x) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl (fun x _ => charged_eq _)
  have r0 : 0 ≤ 𝔼 x, retried (visit n k s x) :=
    Finset.expect_nonneg (fun x _ => retried_nonneg _)
  have hD : (D : ℚ) = 1/32768 := rfl
  unfold Rates
  dsimp only
  refine ⟨ha, ?_⟩
  rw [e, hD]
  generalize (𝔼 x, issued (visit n k s x)) = a at ha ⊢
  generalize (𝔼 x, retried (visit n k s x)) = r at hr r0 ⊢
  nlinarith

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

/-- The retry tail `1/2^389` from the issue and retry probabilities: the one retry route. -/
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

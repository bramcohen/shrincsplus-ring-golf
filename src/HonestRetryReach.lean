import HonestRetryBound

/-! Section 3.2. A rate check only at states reached with both counters
positive. The invariant may relate the rejection history to the slots
remaining. There is no new rate obligation after the final rejection. -/

namespace Alias29.SignRetry
open scoped Classical BigOperators
set_option autoImplicit false
variable {S A : Type}

/-- The counters here are the ones just before entering the loop.
An issuing step has no successor. -/
inductive Reached (v : Visit S A) (fuel slots : ℕ) (initial : S) : ℕ → ℕ → S → Prop
  | start : Reached v fuel slots initial fuel slots initial
  | skip {n k : ℕ} {s t : S} (prev : Reached v fuel slots initial (n+1) (k+1) s)
      (x : A) (step : v n k s x = .skip t) : Reached v fuel slots initial n (k+1) t
  | retry {n k : ℕ} {s t : S} (prev : Reached v fuel slots initial (n+1) (k+1) s)
      (x : A) (step : v n k s x = .retry t) : Reached v fuel slots initial n k t

namespace Reached
variable {v : Visit S A} {fuel slots n k : ℕ} {initial s : S}

theorem limits (r : Reached v fuel slots initial n k s) :
    n ≤ fuel ∧ k ≤ slots ∧ slots - k ≤ fuel - n := by
  induction r <;> omega

/-- A retry count stored in the state agrees with the slot counter,
including the last increment at exhaustion. -/
theorem spent (r : Reached v fuel slots initial n k s) (count : S → ℕ)
    (init : count initial = 0)
    (update : ∀ i j a x, match v i j a x with
      | .issue => True
      | .skip b => count b = count a
      | .retry b => count b = count a + 1) :
    count s + k = slots := by
  induction r with
  | start => simp [init]
  | @skip n k s t _ x step ih =>
    have eq := update n k s x
    rw [step] at eq
    exact (congrArg (· + (k+1)) eq).trans ih
  | @retry n k s t _ x step ih =>
    have eq := update n k s x
    rw [step] at eq
    change count t = count s + 1 at eq
    omega

/-- Extend the transition rule off the reachable states by immediate
issue. On a real execution the extra case is never taken. -/
private noncomputable def total (v : Visit S A) (fuel slots : ℕ) (initial : S) : Visit S A :=
  fun n k s x => if Reached v fuel slots initial (n+1) (k+1) s then v n k s x else .issue

private theorem same_tape (r : Reached v fuel slots initial n k s) (tape : Fin n → A) :
    exhausted (total v fuel slots initial) n k s tape = exhausted v n k s tape := by
  induction n generalizing k s with
  | zero => simp [exhausted]
  | succ n ih =>
    cases k with
    | zero => simp [exhausted]
    | succ k =>
      simp only [exhausted]
      simp only [total, if_pos r]
      cases e : v n k s (tape 0) with
      | issue => rfl
      | skip t => exact ih (r.skip _ e) _
      | retry t => exact ih (r.retry _ e) _

variable [Fintype A] [Nonempty A]

/-- Absolute skip and retry bounds are required only along live
prefixes of this execution, with the correct counter values. -/
theorem absolute
    (skip_le : ∀ n k s, Reached v fuel slots initial (n+1) (k+1) s →
      (𝔼 x, skipped (v n k s x)) ≤ 1 - 1/120000)
    (retry_le : ∀ n k s, Reached v fuel slots initial (n+1) (k+1) s →
      (𝔼 x, retried (v n k s x)) ≤ 1/10^10)
    (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots) :
    failure v fuel slots initial ≤ 1/2^395 := by
  have valid : Valid (total v fuel slots initial) (fun _ => True) fuel slots .absolute := by
    apply Valid.of_absolute
    · intro n _ k _ s _
      by_cases r : Reached v fuel slots initial (n+1) (k+1) s
      · simpa only [total, if_pos r] using skip_le n k s r
      · simp only [total, if_neg r, skipped, Fintype.expect_const]
        norm_num
    · intro n _ k _ s _
      by_cases r : Reached v fuel slots initial (n+1) (k+1) s
      · simpa only [total, if_pos r] using retry_le n k s r
      · simp only [total, if_neg r, retried, Fintype.expect_const]
        norm_num
    · intro n _ k _ s _ x
      cases total v fuel slots initial n k s x <;> trivial
  have eq : failure (total v fuel slots initial) fuel slots initial =
      failure v fuel slots initial := by
    unfold failure
    exact Finset.expect_congr rfl fun tape _ => by rw [same_tape .start tape]
  rw [← eq]
  exact failure_tail_absolute valid hn hk _ trivial

#print axioms limits
#print axioms spent
#print axioms absolute
end Reached
end Alias29.SignRetry

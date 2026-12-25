import PaidRetryMoment

/-! Section 3.3. A stored rejection count determines the remaining
slots. A one-step price is needed only before the last slot is spent,
and a history cannot be longer than the number of attempts made. -/

namespace Alias29.SignRetry.PaidLoop
open ShrincsGolf Alias29.Contest
set_option autoImplicit false

variable {S A : Type} [Fintype A] {p : PaidLoop S A} {fuel slots : Nat}
  {V : Nat → Nat → S → ℝ} {used : S → Nat}

def AtCount (used : S → Nat) (fuel slots n k : Nat) (s : S) :=
  used s + k = slots ∧ used s + n ≤ fuel

/-- Only live steps have a charge. An issue has no successor, a
skip preserves the rejection count and a retry increments it. -/
theorem indexed_of_count
    (done : ∀ n k s, AtCount used fuel slots n k s → n = 0 ∨ k = 0 → 1 ≤ V n k s)
    (update : ∀ n k s, AtCount used fuel slots (n+1) (k+1) s → ∀ a,
      match p.visit n k s a with
      | .issue => True
      | .skip t => used t = used s
      | .retry t => used t = used s + 1)
    (localPrice : ∀ n k s, used s + (k+1) = slots → used s + (n+1) ≤ fuel →
      p.stepPrice V n k s ≤ V (n+1) (k+1) s) :
    p.Indexed (AtCount used fuel slots) V where
  empty _ _ h := done _ _ _ h (Or.inl rfl)
  stop _ _ h := done _ _ _ h (Or.inr rfl)
  step n k s h := localPrice n k s h.1 h.2
  next n k s h a := by
    have u := update n k s h a
    unfold AtCount at h
    cases e : p.visit n k s a <;> rw [e] at u
    · trivial
    · simp only [AtCount]
      omega
    · simp only [AtCount]
      omega

variable [Nonempty A]

/-- The value and state predicate below are suitable for
`moment_of_retry` with the original charge and transition. -/
theorem Indexed.of_count (b : p.Indexed (AtCount used fuel slots) V)
    (init : used p.start = 0) :
    let W := p.entryPrice fuel (V fuel slots p.start)
    p.Bound fuel slots (fun _ => True) W ∧ W fuel slots p.start = V fuel slots p.start :=
  ⟨entry_bound _ _ _ _, b.entry (by simp [AtCount, init])⟩

#print axioms indexed_of_count
#print axioms Indexed.of_count
end Alias29.SignRetry.PaidLoop

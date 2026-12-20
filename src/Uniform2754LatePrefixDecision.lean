import Uniform2754LatePrefixAction

/-! Read the recurrence's test choice from the physical trace. A final
test is compulsory even when there was pending service on that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {μ : Fin n → ℕ}

def decision (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  match atTime tr t with
  | some (.inl (i,z)) =>
    if z then Check.skip else if central k x y i (t+1) then .join else .leave
  | some (.inr _) => .skip
  | none => if t = j ∨ (¬free x tr t ∧ stays k x y tr t) then .old else .skip

theorem Legal.decision (h : Legal k x y tr) (le : t ≤ j)
    (clear : ∀ i ∈ newUses tr t, μ i = 0) :
    cohort k x y tr t μ (Prefix.decision k x y tr t) := by
  unfold Prefix.decision
  cases e : atTime tr t with
  | none =>
    have empty : singles tr t = ∅ := by ext i; simp [singles_iff,e]
    simp only
    split
    · rename_i test
      rcases test with eq|⟨notFree,stay⟩
      · subst t
        exact cohort_old empty h.last (.inl rfl)
      · exact cohort_old empty stay (le.eq_or_lt.imp_right fun lt => ⟨lt,e,notFree⟩)
    · rename_i no
      apply cohort_skip empty
      exact fun g => no (g.2.imp_right fun a => a.2.2)
  | some a =>
    cases a with
    | inl q =>
      obtain ⟨i,z⟩ := q
      have zero := clear i (by rw [uses_single e]; simp)
      unfold atTime at e
      split at e
      · exact cohort_direct h _ z e zero
      · cases e
    | inr p =>
      have empty : singles tr t = ∅ := by ext i; simp [singles_iff,e]
      have lt : t < j := by
        by_contra bad
        simp [atTime,bad] at e
      exact cohort_skip empty (by simp [groupTest,lt.ne,e])

#print axioms Legal.decision
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

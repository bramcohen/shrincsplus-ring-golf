import Uniform2754LatePrefixSelection

/-! The selected move has exactly the physical descriptor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

theorem selected_move (h : Legal k x y tr) (le : t ≤ j)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    Plan.move (rowFor k n j) t s (survivors k x y tr t).card (modeOf x y tr t)
      (selection k x y tr t) = physicalMove k x y tr t := by
  cases e : atTime tr t with
  | none =>
    have eq := (idle_logic h le e center pend).2
    simp only [selection,e,Plan.move,physicalMove,paired,addedAt,eq,idleMove,descriptor,pend]
    by_cases test : t = j ∨ (¬free x tr t ∧ stays k x y tr t) <;> simp [decision,e,test,joined]
  | some a =>
    cases a with
    | inl q =>
      obtain ⟨u,v⟩ := q
      have eq := (actual_service h e).2.2.2
      simp only [selection,e,physicalMove,paired,addedAt,descriptor,decision,eq]
      cases v <;> cases f : decide (¬central k x y u t) <;>
        simp [Plan.move,joined,visitMove,leaveMove,joinMove,pend]
    | inr l =>
      simp [selection,e,physicalMove,paired,addedAt,descriptor,decision,Plan.move,joined,pairMove,pend]

#print axioms selected_move
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

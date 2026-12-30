import HeavySitePolyPass2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Witness
open Donor.Codes
variable {X C : Type} [Fintype X] [DecidableEq X] (s : Scheme X C) (m : Menu s) (P : C → Prop)
  (a : Bucket q) (r : Ticket) (free : Setting) (t : ℕ)

open EndTree

def ForestPass :=
  ∃ (frame : FrameOf) (b : ℕ), frame.site = Cover.outer (Event.path k r) t ∧ b ≤ 1 ∧
    ∀ U ∈ forest (44-t) b, (∀ x ∈ U, ∃ l, frame.marker (Event.tapes k a) (t+2) x.1 x.2 l) →
      PaidOne s m P

theorem actual_score (paid : t ∈ dates j free (Meeting.actual k a r))
    (reg : Event.regular k a r) (preOK : prior k j a r)
    (single : directVisit k a r t ∨ outerVisit k a r t → PaidOne s m P)
    (middle : j < t → t < 36 → ¬ directVisit k a r t → ¬ outerVisit k a r t →
      1 ≤ score s P m)
    (late : 36 ≤ t → j < t → ¬ directVisit k a r t → ¬ outerVisit k a r t →
      ForestPass k s m P a r t) :
    1 ≤ score s P m := by
  obtain ⟨lt,ne⟩ := valid j free _ paid
  have un := unresolved k j a r free paid
  by_cases hit : directVisit k a r t ∨ outerVisit k a r t
  · exact score_one s m P (single hit)
  obtain ⟨nD,nO⟩ := not_or.mp hit
  have after : j < t := by
    by_contra no
    have g := Cover.pre_slot (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
      (Event.digits r) t (preOK t (by omega))
    exact hit (g.resolve_left (not_not.mpr un))
  by_cases early : t < 36
  · exact middle after early nD nO
  obtain ⟨frame,b,eq,bit,ok⟩ := late (by omega) after nD nO
  obtain ⟨U,hU,all⟩ := Cover.late_term (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
    (Event.digits r) t lt (reg.1 t lt) un nD nO frame eq b bit
  exact score_one s m P (ok U hU all)
end Witness

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Witness.actual_score
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

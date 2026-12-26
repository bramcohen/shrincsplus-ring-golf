import OwnerIssueGate
import Uniform2752PaidRatesTight

/-! Apply the one-block selection allowance to the joint draw in
the 2,752 paid loop. Replacing the outside table can change a retry
to an issue. The salt answer alone decides whether to skip. -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Loaded)
open Uniform2752.TreeCost.Owner
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The two selection hypotheses for `strict_issue_charged` on a
ready joint visit. Any prefix which retains the current salt answer
preserves `charged`, even if the visit reads the whole repaint. -/
theorem joint_selection (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ)
    (loaded : Loaded s m)
    (family : ∀ h : Hash, Loop.VisitReads (job mark visit) s (2^25) h)
    (n k : ℕ) (st : St) (g : D → BitVec 256)
    (ready : (access2 cj).ready (n+1) (k+1) st g) (first : k + 1 = slots → st.1 = []) :
    let d := (PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit n k st
    Selection d 1 ∧ ∀ a c, c.1 = a.1 → charged (d c) = charged (d a) := by
  intro d
  refine ⟨selection_history (joint_skip cj T slots loaded family n k st g ready first)
    (joint_retry cj T slots loaded family n k st g ready first), ?_⟩
  obtain ⟨hn, _, hr⟩ := ready
  have gate (z : BitVec 256 × (D → BitVec 256)) :
      charged (d z) = if Digest.select mark st.1 z.1 = none then 0 else 1 := by
    have comp (x : Decision St) : charged x = 1 - skipped x := by
      cases x <;> simp [charged, skipped]
    rw [comp, show d z = _ from joint_visit_eq cj T loaded family st g (by omega) hr z,
      skipped_lift]
    simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
    cases e : Digest.select mark st.1 z.1 with
    | none => simp [skipped]
    | some p => simp only [Option.some_ne_none, if_false]; split <;> simp [skipped]
  intro a c same
  rw [gate, gate, same]

#print axioms joint_selection
end
end Uniform2752.GiveUp

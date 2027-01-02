import Uniform2752InteriorJointRecordSum

/-! JointTermImage2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
  (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
  (t : Columns (finalState u).2.2.1.val z.2)
local notation "S" => fromTickets k q lo hi menu
local notation "Idx" => (RosterFor q u z.2 × TermIndex q)
variable {Ω : Type} (enc : Bucket q → Ticket → Idx → Ω)
local notation "piece" => termPiece k lo hi menu c u z t

theorem recordImage [Fintype Ω] :
    (∑ f, startMean k z.1 (forcedDraw S c u z t f)) =
      ∑ x, startMean k z.1 (groupDraw enc piece x) := by
  rw [← startSum k z.1 (forcedDraw S c u z t),← startSum k z.1 (groupDraw enc piece)]
  apply congrArg (startMean k z.1)
  funext a r
  exact (pieceTotal k lo hi menu c u z t a r).2.symm.trans (groupTotal enc piece a r).symm

theorem recordSupport (recover : ∀ a r i j, piece a r i ≠ 0 → piece a r j ≠ 0 →
      enc a r i = enc a r j → i.2 = j.2 ∧ ∀ v, i.1 (.inr v) = j.1 (.inr v))
    (x : Ω) (a : Bucket q) (r : Ticket) (nz : groupDraw enc piece x a r ≠ 0) :
    ∃ i, enc a r i = x ∧ piece a r i ≠ 0 ∧ groupDraw enc piece x a r = piece a r i := by
  refine groupSupport enc piece a r ?_ x nz
  intro i j hi hj eq
  obtain ⟨terms,guards⟩ := recover a r i j hi hj eq
  exact pieceInj k lo hi menu c u z t a r i j hi hj terms guards

#print axioms recordImage
#print axioms recordSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

import Uniform2752NonceDeskPresence
import Uniform2752NonceDeskForced

/-! NonceDeskPresence2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Uniform2754.Compiler
open CappedWriter (Trial size)
open ReaderService (TicketRow)
open TicketRow (Key)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace ReturnChoice.Source

open ReaderService (Lookup)
open ReaderService.VisibleDesk (UniqueAt)

namespace ReceiptQuery
variable {V W : Type} (x : ReceiptQuery V) (y : ReceiptQuery W)

def Agree : Prop :=
  ((∃ z, x.Candidate z) ↔ ∃ z, y.Candidate z) ∧
  ∀ z w, x.Candidate z → y.Candidate w → z = w

theorem samePresence (eq : x.output = y.output) :
    (∃ z, x.Candidate z) ↔ ∃ z, y.Candidate z := by
  rw [← x.present_iff,← y.present_iff,eq]

theorem sameOutput (a : x.Agree y) : x.output = y.output := by
  cases hx : x.output with
  | none =>
    exact (y.absent_iff.mpr (fun h => (x.absent_iff.mp hx) (a.1.mpr h))).symm
  | some z =>
    have cx := x.actual hx
    obtain ⟨w,hw⟩ := y.present_iff.mpr (a.1.mp ⟨z,cx⟩)
    exact (congrArg some (a.2 z w cx (y.actual hw))).trans hw.symm

theorem agree_iff (ux : UniqueAt x.Candidate) (uy : UniqueAt y.Candidate) :
    x.Agree y ↔ x.output = y.output := by
  refine ⟨x.sameOutput y,fun eq => ⟨x.samePresence y eq,?_⟩⟩
  intro z w cz cw
  exact Option.some.inj (((x.actual_iff ux z).mpr cz).symm.trans
    (eq.trans ((y.actual_iff uy w).mpr cw)))

#print axioms samePresence
#print axioms sameOutput
#print axioms agree_iff
end ReceiptQuery
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

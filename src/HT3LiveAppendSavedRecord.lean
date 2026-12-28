import HT3LiveSavedJoinedRecord
import HT3LaunchOffer2752

/-! Statement and proofs; built by the lead before landing.

After an append tip whose hash entry is saved, the saved entry leaves a joined record of the answer at the
destination of the tip. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem AppendTip.saved_record {m : Mode} {u t v : MachineState} {j n : Nat} {a d : Word}
    {answer : BitVec 256} (b : AppendTip m u j a d n) (same : TopHash.slot t = TopHash.slot u)
    (saved : TopHash.Saved t v answer (Frames.w n) 0 1) :
    JoinedRecord v d (Frames.w n) 0 answer 1 := by
  have r := saved.joined_record
  rw [same,b.dest] at r
  exact r

#print axioms AppendTip.saved_record
end Alias29.U2752.HT3.Launch.Group

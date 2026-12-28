import HT3LiveAppendSavedRecord
import HT3LaunchEmptyRead2752

/-! Statement and proofs; built by the lead before landing.

After a seek step that keeps the machine and a saved hash entry at the same slot, the label word at the new record is zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem AppendTip.saved_label {m : Mode} {u t v : MachineState} {j n : Nat} {a d : Word}
    {answer : BitVec 256} (b : AppendTip m u j a d n) (same : TopHash.slot t = TopHash.slot u)
    (saved : TopHash.Saved t v answer (Frames.w n) 0 1) : TopSeek.label v d = 0 :=
  (b.saved_record same saved).zero

#print axioms AppendTip.saved_label
end Alias29.U2752.HT3.Launch.Group

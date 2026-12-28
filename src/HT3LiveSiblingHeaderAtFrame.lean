import HT3LiveSiblingHeaderRead
import TopHashPacket

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 has the header word of the frame at its frame register as it was
before. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.header_at_frame {m : Mode} {x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r) :
    TopHash.header w = x.getMem (Frames.addr 256 + 32) := by
  unfold TopHash.header
  rw [b.frame]
  exact b.header_read

#print axioms SiblingPair.header_at_frame
end Alias29.U2752.HT3.Launch

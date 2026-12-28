import HT3LaunchRight2752

/-! Statement and proofs; built by the lead before landing.

At the right tip, the parent word of the source frame is the address of frame 256. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightTip.source_parent {m : Mode} {s t : MachineState} (r : RightTip m s t) :
    TopSeek.word s (Frames.addr 513) 20 = Frames.addr 256 := by
  have q := r.parent
  rw [TopHash.parent,r.frame,MachineState.getMem,r.kept.mem] at q
  exact q

#print axioms RightTip.source_parent
end Alias29.U2752.HT3.Launch

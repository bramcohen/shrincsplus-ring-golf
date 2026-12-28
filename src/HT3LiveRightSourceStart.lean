import HT3LaunchRight2752
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

At the right tip, the first word of the source frame is the start address of the slot area. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightTip.source_start {m : Mode} {s t : MachineState} (r : RightTip m s t) :
    TopSeek.word s (Frames.addr 513) 0 = 0x4bbcb8 := by
  have q := r.start
  rw [TopHash.start,r.frame,MachineState.getMem,r.kept.mem] at q
  rw [← TopSeek.first_eq]
  exact q

#print axioms RightTip.source_start
end Alias29.U2752.HT3.Launch

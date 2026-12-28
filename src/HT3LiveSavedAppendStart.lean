import HT3LiveSavedTipStart
import HT3LiveSaveFrameRead
import HT3LaunchAppend2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan of an offered tip, the start word of its frame is the start of the tip. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Offered.exit_start {m : Mode} {h : Hash} {u v y : MachineState} {j n : Nat} {a d : Word}
    (b : Offered m h u v j a d n) (out : TopTwins.Exit v y n (seek m + 0x238)) :
    TopSeek.word y (Frames.addr j) 0 = a :=
  saved_tip_start b.input.frame b.input.start
    (save_frame_read (by have := b.input.bounds.1; omega) b.input.bounds.2 b.input.high b.keep)
    b.frame out

#print axioms Offered.exit_start
end Alias29.U2752.HT3.Launch.Group

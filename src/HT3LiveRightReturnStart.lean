import HT3LiveRightStoredStart
import HT3LiveRightExitFrame
import HT3LiveExitStart

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the first word of the frame at the frame register is the
start address of the slot area. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.return_start {m : Mode} {s t u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (r : RightTip m s t) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (x.getReg .x4) 0 = 0x4bbcb8 := by
  rw [e.exit_frame out]
  exact (out.start_word e.frame).trans (e.stored_start r)

#print axioms RightEntry.return_start
end Alias29.U2752.HT3.Launch

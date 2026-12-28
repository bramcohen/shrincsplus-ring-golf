import HT3LiveRightStoredParent
import HT3LiveRightExitFrame
import HT3LiveTwinExitKeep

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the parent word of the frame at the frame register is the
address of frame 256. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.return_parent {m : Mode} {s t u x : MachineState} {a : BitVec 256} {base : Word}
    (r : RightTip m s t) (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.field x 20 = Frames.addr 256 := by
  rw [← e.stored_parent r]
  change (extractWord32 (x.getMem (x.getReg .x4 + 16)) 1).zeroExtend 64 =
    (extractWord32 (u.getMem (Frames.addr 513 + 16)) 1).zeroExtend 64
  rw [e.exit_frame out]
  rw [out.keep_other (Frames.addr 513 + 16) ?_ ?_ (fun i hi => absurd hi (Nat.not_lt_zero _))]
  · rw [e.frame]
    decide
  · rw [e.slot]
    decide

#print axioms RightEntry.return_parent
end Alias29.U2752.HT3.Launch

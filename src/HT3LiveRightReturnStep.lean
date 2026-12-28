import HT3LiveRightExitStepRead
import HT3LiveRightStoredStep

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry whose parent state has step one, the step word of frame 256 is
still one. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.return_step {m : Mode} {s u v x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (par : HT3.FirstEntry.Parent v s) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 256) 24 = 1 := by
  have h := e.stored_step par
  change (extractWord32 (u.getMem (Frames.addr 256 + 24)) 0).zeroExtend 64 = 1 at h
  change (extractWord32 (x.getMem (Frames.addr 256 + 24)) 0).zeroExtend 64 = 1
  rw [e.exit_step_read out]
  exact h

#print axioms RightEntry.return_step
end Alias29.U2752.HT3.Launch

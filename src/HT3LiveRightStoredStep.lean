import HT3LiveRightStepRead
import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the step word of frame 256, so it is still one when it was one in the parent
state of the first return. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.stored_step {m : Mode} {s u v : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) (par : HT3.FirstEntry.Parent v s) :
    TopSeek.word u (Frames.addr 256) 24 = 1 := by
  change (extractWord32 (u.getMem (Frames.addr 256 + 24)) 0).zeroExtend 64 = 1
  rw [e.step_read]
  exact par.step

#print axioms RightEntry.stored_step
end Alias29.U2752.HT3.Launch

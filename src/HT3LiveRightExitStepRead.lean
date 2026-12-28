import HT3LiveTwinExitKeep
import HT3LiveRightStepRead

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the step word of frame 256 is as it was before the scan. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_step_read {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    x.getMem (Frames.addr 256 + 24) = u.getMem (Frames.addr 256 + 24) := by
  apply out.keep_other (Frames.addr 256 + 24)
  · rw [e.frame]
    decide
  · rw [e.slot]
    decide
  · intro i hi
    exact absurd hi (Nat.not_lt_zero _)

#print axioms RightEntry.exit_step_read
end Alias29.U2752.HT3.Launch

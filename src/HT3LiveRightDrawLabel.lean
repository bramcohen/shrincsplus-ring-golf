import HT3LiveRightExitLabel

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry and a memory-preserving step, the label word of the first record
is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.draw_zero_label {m : Mode} {s u x v : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x v) :
    TopSeek.label v 0x4bbcb8 = 0 := by
  have h := e.exit_zero_label out
  have mem : v.getMem 0x4bbcd0 = x.getMem 0x4bbcd0 := congrFun kept.mem 0x4bbcd0
  change (extractWord32 (x.getMem 0x4bbcd0) 0).zeroExtend 64 = 0 at h
  change (extractWord32 (v.getMem 0x4bbcd0) 0).zeroExtend 64 = 0
  rw [mem]
  exact h

#print axioms RightEntry.draw_zero_label
end Alias29.U2752.HT3.Launch

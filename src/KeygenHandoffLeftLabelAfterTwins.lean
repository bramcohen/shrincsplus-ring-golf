import HT3LiveRightExitLeftLabelRead
import HT3LiveRightExitLabel

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, a zero label of the first record before the scan is a zero
label after it. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_left_zero_label {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base)
    (zero : TopSeek.label u 0x4bbb50 = 0) : TopSeek.label x 0x4bbb50 = 0 := by
  have read := e.exit_left_label_read out
  have sel : ∀ y : MachineState, TopSeek.label y 0x4bbb50 = (extractWord32 (y.getMem 0x4bbb68) 0).zeroExtend 64 :=
    fun y => by unfold TopSeek.label TopSeek.word; rfl
  rw [sel] at zero ⊢
  rw [read]
  exact zero

#print axioms RightEntry.exit_left_zero_label
end Alias29.U2752.HT3.Launch

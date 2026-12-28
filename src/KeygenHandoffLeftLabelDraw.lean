import TopSeekPartner
import HT3LaunchPartner2752

/-! Statement and proofs; built by the lead before landing.

A kept state has the label of the first record at 0x4bbb50 of its source state, so a zero label there stays
zero. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.left_label_zero {x v : MachineState} (kept : TopSeek.Kept x v)
    (zero : TopSeek.label x 0x4bbb50 = 0) : TopSeek.label v 0x4bbb50 = 0 := by
  have read : v.getMem 0x4bbb68 = x.getMem 0x4bbb68 := by
    first
    | exact congrFun kept.mem 0x4bbb68
    | (rw [MachineState.getMem, MachineState.getMem, kept.mem])
  have sel : ∀ y : MachineState, TopSeek.label y 0x4bbb50 = (extractWord32 (y.getMem 0x4bbb68) 0).zeroExtend 64 :=
    fun y => by unfold TopSeek.label TopSeek.word; rfl
  rw [sel] at zero ⊢
  rw [read]
  exact zero

#print axioms Kept.left_label_zero
end Alias29.U2752.TopSeek

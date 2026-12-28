import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the word at 0x4bbb68, the label word of the first record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.left_label_read {m : Mode} {s u : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) : u.getMem 0x4bbb68 = s.getMem 0x4bbb68 :=
  e.keep 0x4bbb68 (.inr (by decide)) (.inl (by decide))

#print axioms RightEntry.left_label_read
end Alias29.U2752.HT3.Launch

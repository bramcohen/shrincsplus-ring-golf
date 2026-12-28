import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the step doubleword of frame 256 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.step_read {m : Mode} {s u : MachineState} {a : BitVec 256} (e : RightEntry m s u a) :
    u.getMem (Frames.addr 256 + 24) = s.getMem (Frames.addr 256 + 24) :=
  e.keep (Frames.addr 256 + 24) (.inr (by decide)) (.inl (by decide))

#print axioms RightEntry.step_read
end Alias29.U2752.HT3.Launch

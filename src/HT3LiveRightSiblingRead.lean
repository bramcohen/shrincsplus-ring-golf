import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the first doubleword of frame 512 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.sibling_read {m : Mode} {s u : MachineState} {a : BitVec 256} (e : RightEntry m s u a) :
    u.getMem (Frames.addr 512) = s.getMem (Frames.addr 512) :=
  e.keep (Frames.addr 512) (.inr (by decide)) (.inl (by decide))

#print axioms RightEntry.sibling_read
end Alias29.U2752.HT3.Launch

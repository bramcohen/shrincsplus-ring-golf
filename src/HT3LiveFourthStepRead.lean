import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

A fresh entry of the fourth tip keeps the step word of frame 257. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem FreshEntry.fourth_step_read {m : Mode} {h : Hash} {v u : MachineState} {ans : BitVec 256}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) :
    u.getMem (Frames.addr 257 + 24) = v.getMem (Frames.addr 257 + 24) :=
  e.keep (Frames.addr 257 + 24) (.inr (by decide)) (.inl (by decide))

#print axioms FreshEntry.fourth_step_read
end Alias29.U2752.HT3.Launch

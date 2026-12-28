import HT3LaunchFourthStore2752


/-! Statement and proofs; built by the lead before landing.

A fresh entry of the fourth tip keeps the parent word of frame 515. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_parent_read {m : Mode} {h : Hash} {v u : MachineState} {a : BitVec 256}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) :
    u.getMem (Frames.addr 515 + 16) = v.getMem (Frames.addr 515 + 16) :=
  e.keep (Frames.addr 515 + 16) (.inr (by decide)) (.inl (by decide))

#print axioms FreshEntry.fourth_parent_read
end Alias29.U2752.HT3.Launch

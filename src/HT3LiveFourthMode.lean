import HT3LaunchFourthStore2752


/-! Statement and proofs; built by the lead before landing.

A fresh entry of the fourth tip has the mode register zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_mode {m : Mode} {h : Hash} {s v u : MachineState} {k : Nat} {a : BitVec 256}
    (f : FourthSeek m h s v k) (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) :
    u.getReg .x7 = 0 :=
  (e.regs .x7 (by decide)).trans f.mode

#print axioms FreshEntry.fourth_mode
end Alias29.U2752.HT3.Launch

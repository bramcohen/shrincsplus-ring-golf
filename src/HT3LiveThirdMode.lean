import HT3LaunchThirdStore2752

/-! Statement and proofs; built by the lead before landing.

The third entry has the mode register zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.zero_mode {m : Mode} {h : Hash} {s v u : MachineState} (a : ThirdSeek m h s v)
    (e : ThirdEntry m h s v u) : u.getReg .x7 = 0 :=
  (e.regs .x7 (by decide)).trans a.mode

#print axioms ThirdEntry.zero_mode
end Alias29.U2752.HT3.Launch

import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the third return and a kept seek step, the mode register is zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.seek_mode {m : Mode} {u w y : MachineState} {j : Nat}
    (b : ThirdReturn m u w j) (kept : TopSeek.Kept w y) : y.getReg .x7 = 0 :=
  (kept.regs .x7 (by decide)).trans b.mode

#print axioms ThirdReturn.seek_mode
end Alias29.U2752.HT3.Launch

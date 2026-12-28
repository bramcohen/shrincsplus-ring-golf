import HT3LiveFourthRoot
import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

In the second pair state after the fourth seek, the root register still holds 0x92040. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.root_reg {m : Mode} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : FourthSeek m h s v k) (b : SecondPair m h s v t) : t.getReg .x6 = 0x92040 :=
  (b.regs .x6 (by decide)).trans a.root_reg

#print axioms SecondPair.root_reg
end Alias29.U2752.HT3.Launch

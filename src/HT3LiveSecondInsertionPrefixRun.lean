import HT3LiveFourthSeekCost
import HT3LiveSecondInsertionCost

/-! Statement and proofs; built by the lead before landing.

The fourth seek followed by the second insertion runs in the summed step and cost counts. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.prefix_run {m : Mode} {h : Hash} {s v t u : MachineState} {k : Nat}
    (f : FourthSeek m h s v k) (b : SecondInsertion m h s v t u) :
    Runs m h s u (456+k) (1191+k) 5 :=
  LeafAll.price_eq (LeafAll.join f.cost b.cost) (by omega) (by omega) rfl

#print axioms SecondInsertion.prefix_run
end Alias29.U2752.HT3.Launch

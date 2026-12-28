import HT3LaunchSecondInsert2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The second insertion runs 144 steps and two HASH blocks. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.cost {m : Mode} {h : Hash} {s v t u : MachineState}
    (b : SecondInsertion m h s v t u) : Runs m h v u 144 438 2 :=
  LeafAll.price_eq (LeafAll.join b.front b.run) (by omega) (by omega) rfl

#print axioms SecondInsertion.cost
end Alias29.U2752.HT3.Launch

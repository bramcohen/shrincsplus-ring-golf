import HT3LiveSecondInsertionCost
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the second insertion extends a retained range over the first 389340 leaf words by 144 steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.retained_range {h : Hash} {initial s v t u : MachineState} {n : Nat}
    (b : SecondInsertion .sign h s v t u) (marks : Retained.Range h initial v 0 389340 n) :
    Retained.Range h initial u 0 389340 (n+144) :=
  marks.trans (Retained.skip ⟨438,2,b.cost⟩ marks.bound b.marks)

#print axioms SecondInsertion.retained_range
end Alias29.U2752.HT3.Launch

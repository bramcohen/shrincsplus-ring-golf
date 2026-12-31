import HT3LaunchInsert2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The first insertion keeps the retained range of the leaf digits intact. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstInsertion.retained_range {h : Hash} {initial s u : MachineState} {n k : Nat}
    (b : FirstInsertion .sign h s u) (path : Runs .sign h s u (148+k) (442+k) 2)
    (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial u 0 389340 (n+(148+k)) :=
  marks.trans (Retained.skip ⟨442+k,2,path⟩ marks.bound b.marks)

#print axioms FirstInsertion.retained_range
end Alias29.U2752.HT3.Launch

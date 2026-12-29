import HT3LaunchUp2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The first ascent keeps the retained range of the leaf digits intact. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstAscent.retained_range {h : Hash} {initial s v : MachineState} {n k : Nat}
    (a : FirstAscent .sign h s v) (path : Runs .sign h s v (169+k) (463+k) 2)
    (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial v 0 389340 (n+(169+k)) :=
  marks.trans (Retained.skip ⟨463+k,2,path⟩ marks.bound a.marks)

#print axioms FirstAscent.retained_range
end Alias29.U2752.HT3.Launch

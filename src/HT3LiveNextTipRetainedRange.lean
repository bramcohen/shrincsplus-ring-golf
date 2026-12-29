import HT3LaunchDown2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the next tip extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem NextTip.retained_range {h : Hash} {initial s v : MachineState} {k n : Nat}
    (a : NextTip .sign h s v) (path : Runs .sign h s v (205+k) (499+k) 2)
    (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial v 0 389340 (n+(205+k)) :=
  marks.trans (Retained.skip ⟨499+k,2,path⟩ marks.bound a.marks)

#print axioms NextTip.retained_range
end Alias29.U2752.HT3.Launch

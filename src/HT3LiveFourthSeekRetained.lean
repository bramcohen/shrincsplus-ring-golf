import HT3LiveFourthSeekCost
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the fourth seek extends a retained range over the first 389340 leaf words by its 312 plus the scan steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.retained_range {h : Hash} {initial s v : MachineState} {k n : Nat}
    (f : FourthSeek .sign h s v k) (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial v 0 389340 (n+(312+k)) :=
  marks.trans (Retained.skip ⟨753+k,3,f.cost⟩ marks.bound f.marks)

#print axioms FourthSeek.retained_range
end Alias29.U2752.HT3.Launch

import HT3LaunchLazyLoaded2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the advanced lazy state extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.retained_range {h : Hash} {initial s x z y t f : MachineState} {i k j n : Nat}
    (b : Advanced .sign h s x z y t f i k j) (marks : Retained.Range h initial t 0 389340 n) :
    Retained.Range h initial f 0 389340 (n+j) :=
  marks.trans (Retained.skip ⟨j+147,1,b.run⟩ marks.bound b.marks)

#print axioms Advanced.retained_range
end Alias29.U2752.HT3.Launch.Group.Lazy

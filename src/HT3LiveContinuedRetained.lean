import HT3LaunchRefilled2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the continued run extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Continued.retained_range {h : Hash} {initial s x z y : MachineState} {i p : Nat}
    (c : Continued .sign h s x z y i) (marks : Retained.Range h initial z 0 389340 p) :
    Retained.Range h initial y 0 389340 (p+i) :=
  marks.trans (Retained.skip ⟨i+147,1,c.run⟩ marks.bound c.marks)

#print axioms Continued.retained_range
end Alias29.U2752.HT3.Launch.Group

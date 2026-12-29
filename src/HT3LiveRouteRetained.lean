import HT3LaunchRoute2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the route extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Route.retained_range {h : Hash} {initial s v x z y : MachineState} {i j n p : Nat}
    (r : Route .sign h s v x z y i j n) (marks : Retained.Range h initial z 0 389340 p) :
    Retained.Range h initial y 0 389340 (p+i) :=
  marks.trans (Retained.skip ⟨j,n,r.run⟩ marks.bound r.marks)

#print axioms Route.retained_range
end Alias29.U2752.HT3.Launch.Group

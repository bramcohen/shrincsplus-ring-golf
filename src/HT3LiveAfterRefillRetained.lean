import HT3LaunchRefillMatch2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the state after the refill extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.retained_range {h : Hash} {initial s x z t : MachineState} {i p : Nat}
    (a : AfterRefill .sign h s x z t i) (marks : Retained.Range h initial z 0 389340 p) :
    Retained.Range h initial t 0 389340 (p+i) :=
  marks.trans (Retained.skip ⟨i+147,1,a.run⟩ marks.bound a.marks)

#print axioms AfterRefill.retained_range
end Alias29.U2752.HT3.Launch.Group

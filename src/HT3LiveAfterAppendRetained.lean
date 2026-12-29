import HT3LaunchAfterAppend2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the state after the append extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterAppend.retained_range {h : Hash} {initial s x z t w : MachineState} {i k p : Nat}
    (a : AfterAppend .sign h s x z t w i k) (marks : Retained.Range h initial z 0 389340 p) :
    Retained.Range h initial w 0 389340 (p+k) :=
  marks.trans (Retained.skip ⟨k+294,2,a.run⟩ marks.bound a.marks)

#print axioms AfterAppend.retained_range
end Alias29.U2752.HT3.Launch.Group

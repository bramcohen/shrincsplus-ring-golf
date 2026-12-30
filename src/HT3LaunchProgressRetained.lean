import HT3LaunchLazyLoop2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, an open row's progress extends a retained range over the first 389340 leaf words by its billed steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Progress.retained_range {h : Hash} {initial s start u : MachineState} {j n' r : Nat}
    {c : Nat → Nat} {a : Draw} {k n : Nat} {b : Bill}
    (p : Progress .sign h s start u j n' r c a k b)
    (marks : Retained.Range h initial start 0 389340 n) :
    Retained.Range h initial u 0 389340 (n+b.steps) :=
  marks.trans (Retained.skip ⟨_,b.blocks,p.run⟩ marks.bound p.marks)

#print axioms Progress.retained_range
end Alias29.U2752.HT3.Launch.Group.Lazy

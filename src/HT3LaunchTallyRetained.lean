import HT3LaunchLazyTally2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, a lazy tally extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Tally.retained_range {h : Hash} {initial s start u : MachineState} {c d : Nat → Nat}
    {j steps draws pairs x y : Nat} {halted : Bool} {n : Nat}
    (p : Tally .sign h s start u c d j steps draws pairs x y halted)
    (marks : Retained.Range h initial start 0 389340 n) :
    Retained.Range h initial u 0 389340 (n+(steps+x)) :=
  marks.trans (Retained.skip ⟨_,draws+pairs+y,p.run⟩ marks.bound p.marks)

#print axioms Tally.retained_range
end Alias29.U2752.HT3.Launch.Group.Lazy

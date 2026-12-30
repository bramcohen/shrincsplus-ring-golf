import HT3LaunchLazyResume2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, checked intervening work extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Work.retained_range {h : Hash} {initial s u z : MachineState} {c e : Nat → Nat}
    {j steps blocks n : Nat}
    (b : Work .sign h s u z c e j steps blocks) (marks : Retained.Range h initial u 0 389340 n) :
    Retained.Range h initial z 0 389340 (n+steps) :=
  marks.trans (Retained.skip ⟨_,blocks,b.run⟩ marks.bound b.marks)

#print axioms Work.retained_range
end Alias29.U2752.HT3.Launch.Group.Lazy

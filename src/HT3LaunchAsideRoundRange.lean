import HT3LaunchLazyBalance2752
import HT3LaunchWorkRetained
import HT3LazyTransitionRange

/-! Statement and proofs; built by the lead before landing.

In sign mode, an aside followed by a round extends a retained range by both step counts. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Aside.round_range {h : Hash} {initial s u t z : MachineState} {c d : Nat → Nat}
    {a : Draw} {x y n : Nat} (w : Aside .sign h s u t c d a.j x y)
    (scan : Round .sign h s t z d a 25 30 0)
    (marks : Retained.Range h initial u 0 389340 n) :
    Retained.Range h initial z 0 389340 (n+x+30) :=
  transition_range (w.toWork.retained_range marks) scan

#print axioms Aside.round_range
end Alias29.U2752.HT3.Launch.Group.Lazy

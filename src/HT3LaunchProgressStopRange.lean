import HT3LaunchProgressRetained
import HT3LaunchStopRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, an open row's progress followed by its stop extends a retained range by both step counts. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Stop.progress_range {h : Hash} {initial s start u z : MachineState} {j n' r : Nat}
    {c : Nat → Nat} {a : Draw} {k steps n : Nat} {b : Bill}
    (p : Progress .sign h s start u j n' r c a k b) (out : Stop .sign h s u z c a k steps)
    (marks : Retained.Range h initial start 0 389340 n) :
    Retained.Range h initial z 0 389340 (n+b.steps+steps) :=
  out.retained_range (p.retained_range marks)

#print axioms Stop.progress_range
end Alias29.U2752.HT3.Launch.Group.Lazy

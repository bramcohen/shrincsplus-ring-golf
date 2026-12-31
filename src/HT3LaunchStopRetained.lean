import HT3LaunchLazyDispatch2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, a stopped lazy search extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Stop.retained_range {h : Hash} {initial s u z : MachineState} {c : Nat → Nat} {a : Draw}
    {k steps n : Nat}
    (out : Stop .sign h s u z c a k steps) (marks : Retained.Range h initial u 0 389340 n) :
    Retained.Range h initial z 0 389340 (n+steps) :=
  marks.trans (Retained.skip ⟨steps,0,out.run⟩ marks.bound out.marks)

#print axioms Stop.retained_range
end Alias29.U2752.HT3.Launch.Group.Lazy

import HT3LaunchGroupTip2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

A built group in sign mode skips the retained range of the signer: the counted run of the group is a
trace that leaves the retained marks alone, so the retained range moves from the start of the run to
its end and grows by the steps of the run. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {h : Hash} {s u v initial : MachineState} {w ws : List Word} {j n steps cycles blocks : Nat}
  {d : Word}

theorem Built.retained_range (marks : Retained.Range h initial u 0 389340 n)
    (run : LeafMark.Runs .sign h u v steps cycles blocks) (built : Built .sign s u v w ws j d) :
    Retained.Range h initial v 0 389340 (n+steps) :=
  marks.trans (Retained.skip ⟨cycles,blocks,run⟩ marks.bound built.preserved.marks)

#print axioms Built.retained_range
end Alias29.U2752.HT3.Launch.Group

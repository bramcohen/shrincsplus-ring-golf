import HT3LaunchLazyExecute2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

A lazy transition in sign mode leaves the retained marks of the signer unchanged: the run of the
transition is a trace that skips the retained range, so the retained range of the signer state moves
from the transition input to its result and grows by the steps of the transition. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {h : Hash} {s f z initial : MachineState} {a : Draw} {w : List Word}
  {k n count p steps blocks : Nat}

theorem transition_range (marks : Retained.Range h initial f 0 389340 n)
    (b : Transition .sign h s f z a w k count p steps blocks) :
    Retained.Range h initial z 0 389340 (n+steps) :=
  marks.trans (Retained.skip ⟨_,blocks,b.run⟩ marks.bound b.marks)

#print axioms transition_range
end Alias29.U2752.HT3.Launch.Group.Lazy

import HT3LazyMissSteps
import HT3LazyTransitionRange

/-! Statement and proofs; built by the lead before landing.

A lazy transition in sign mode that misses every remaining partner moves the retained range of the signer forward by a fixed number of steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.range_of_miss {h : Hash} {s f z initial : MachineState} {a : Draw}
    {w : List Word} {k n count p steps blocks : Nat}
    (marks : Retained.Range h initial f 0 389340 n)
    (b : Transition .sign h s f z a w k count p steps blocks) (no : a.missed f a.remaining) :
    Retained.Range h initial z 0 389340 (n + (k + (4*a.remaining + 5))) := by
  have r := transition_range marks b
  rw [b.steps_of_miss no] at r
  exact r

#print axioms Transition.range_of_miss
end Alias29.U2752.HT3.Launch.Group.Lazy

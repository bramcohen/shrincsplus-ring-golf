import HT3LaunchLazyService2752
import HT3LaunchBalanceTurnState

/-! Statement and proofs; built by the lead before landing.

A zero-block round on a balanced demand turns to the opposite tip, carries the caller state of the launch forward, and leaves every distant frame's work as an ordinary intervening execution. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Round.exhausted_state {m : Mode} {h : Hash} {entry s u t : MachineState}
    {c : Nat → Nat} {a : Draw} {x : Nat} (scan : Round m h s u t c a 25 x 0)
    (d : Demand u c a) (balanced : Balanced c a) (inv : Inventory s u c)
    (room : c a.j < Frames.capacity a.j) (state : CallerState entry u) :
    Asking m t c a.otherSide ∧ CallerState entry t ∧
      ∀ i, Away a.j i → Work m h s u t c c i x 0 := by
  obtain ⟨_, _, miss, _⟩ := scan.result.resolve_right (by rintro ⟨h1, _⟩; omega)
  obtain ⟨ask, state'⟩ := balanced.turn_state d room miss state
  refine ⟨ask, state', fun i away => ?_⟩
  have w := scan.work d inv room away.1 away.2.1
  rwa [bump.zero] at w

#print axioms Round.exhausted_state
end Alias29.U2752.HT3.Launch.Group.Lazy

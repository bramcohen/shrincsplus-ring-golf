import HT3LaunchSavedState
import HT3LaunchLazyBalance2752

/-! Statement and proofs; built by the lead before landing.

Turning to the other side of an exhausted row carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Balanced.turn_state {m : Mode} {entry u z : MachineState} {c : Nat → Nat} {a : Draw}
    (b : Balanced c a) (p : Demand u c a) (room : c a.j < Frames.capacity a.j)
    (miss : Exhausted m u z a) (state : CallerState entry u) :
    Asking m z c a.otherSide ∧ CallerState entry z := by
  have hj : a.j ≤ 824 := by
    have := p.hi
    omega
  exact ⟨b.turn p room miss, miss.toSaved.callerState hj state⟩

#print axioms Balanced.turn_state
end Alias29.U2752.HT3.Launch.Group.Lazy

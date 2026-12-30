import HT3LaunchLazyCarry2752
import HT3LaunchTransitionState

/-! Statement and proofs; built by the lead before landing.

A lazy round on a demanded row with room carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Round.callerState {m : Mode} {h : Hash} {entry s u z : MachineState} {c : Nat → Nat}
    {a : Draw} {k steps blocks : Nat} (b : Round m h s u z c a k steps blocks)
    (d : Demand u c a) (inv : Inventory s u c) (room : c a.j < Frames.capacity a.j)
    (state : CallerState entry u) : CallerState entry z := by
  have hj : a.j ≤ 824 := by
    have := d.hi
    omega
  exact Transition.callerState b (inv.output d.lo d.hi room) hj state

#print axioms Round.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

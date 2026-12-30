import HT3LaunchLazyVisit2752
import HT3LaunchRoundState

/-! Statement and proofs; built by the lead before landing.

A lazy visit carries the caller state of the launch forward through its partner scan. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Visit.callerState {m : Mode} {h : Hash} {entry s u t z : MachineState} {c : Nat → Nat}
    {a : Draw} {x y b : Nat} (v : Visit m h s u t z c a x y b) (ask : Asking m u c a)
    (state : CallerState entry t) : CallerState entry z := by
  obtain ⟨lt, hi, _⟩ := ask.nodes
  have parent := v.picked.work a.j (lt.trans hi) (ne_of_lt lt)
  have room := parent.length.symm ▸ ask.room
  exact Round.callerState v.search v.picked.arrival.toDemand parent.inventory room state

#print axioms Visit.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

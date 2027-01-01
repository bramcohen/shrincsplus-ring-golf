import HT3LaunchLazyPick2752
import HT3LaunchAppendedState
import HT3LaunchCallerDescend

/-! Statement and proofs; built by the lead before landing.

A lazy pick carries the caller state of the launch forward through its descent and its tip append. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Picked.callerState {m : Mode} {h : Hash} {entry s u t : MachineState} {c : Nat → Nat}
    {a : Draw} {steps : Nat} (p : Picked m h s u t c a steps) (state : CallerState entry u) :
    CallerState entry t := by
  obtain ⟨w, v, _, keep, filled, _⟩ := p.trace
  exact Appended.callerState filled.append (state.descend keep)

#print axioms Picked.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

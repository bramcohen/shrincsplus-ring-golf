import HT3LaunchLazySearch2752
import HT3LaunchSavedState

/-! Statement and proofs; built by the lead before landing.

An exhausted partner search carries the caller state of the launch forward, as long as its frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Exhausted.callerState {m : Mode} {entry u t : MachineState} {a : Draw}
    (b : Exhausted m u t a) (hj : a.j ≤ 824) (state : CallerState entry u) :
    CallerState entry t :=
  b.toSaved.callerState hj state

#print axioms Exhausted.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

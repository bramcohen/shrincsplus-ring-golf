import HT3LaunchVisitState
import HT3LaunchPickedState

/-! Statement and proofs; built by the lead before landing.

A lazy visit carries the caller state of the launch forward from the start of its pick. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Visit.full_callerState {m : Mode} {h : Hash} {entry s u t z : MachineState}
    {c : Nat → Nat} {a : Draw} {x y b : Nat} (v : Visit m h s u t z c a x y b)
    (ask : Asking m u c a) (state : CallerState entry u) : CallerState entry z :=
  v.callerState ask (v.picked.callerState state)

#print axioms Visit.full_callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

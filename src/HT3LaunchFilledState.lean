import HT3LaunchLazyTip2752
import HT3LaunchAppendedState

/-! Statement and proofs; built by the lead before landing.

A filled tip carries the caller state of the launch forward through its append. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Filled.callerState {m : Mode} {h : Hash} {entry s u v z : MachineState}
    {c : Nat → Nat} {j : Nat} (b : Filled m h s u v z c j) (state : CallerState entry u) :
    CallerState entry z :=
  Appended.callerState b.append state

#print axioms Filled.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

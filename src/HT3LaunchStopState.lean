import HT3LaunchStopStack
import HT3LaunchStopFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A stopped lazy search carries the caller state of the launch forward, as long as its frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Stop.callerState {m : Mode} {h : Hash} {entry s u z : MachineState} {c : Nat → Nat}
    {a : Draw} {k steps : Nat} (b : Stop m h s u z c a k steps) (hj : a.j ≤ 824)
    (state : CallerState entry u) : CallerState entry z :=
  state.move b.stack (b.callerFrame hj)

#print axioms Stop.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

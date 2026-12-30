import HT3LaunchCrossedStack
import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

Crossing a left record to the right child carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Crossed.callerState {m : Mode} {entry s u v : MachineState} {w : List Word} {j : Nat}
    {l : Word} (c : Crossed m s u v w j l) (hj : j ≤ 824) (a : CallerState entry u) :
    CallerState entry v :=
  a.move c.stack (c.callerFrame hj)

#print axioms Crossed.callerState
end Alias29.U2752.HT3.Launch.Group

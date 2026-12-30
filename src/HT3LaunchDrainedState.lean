import HT3LaunchDrain2752
import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

Draining a lazy row carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Drained.callerState {m : Mode} {entry s u v : MachineState} {w : List Word} {j : Nat}
    (d : Drained m s u v w j) (hj : j ≤ 824) (a : CallerState entry u) :
    CallerState entry v :=
  a.move (d.regs .x2 (by decide)) (d.callerFrame hj)

#print axioms Drained.callerState
end Alias29.U2752.HT3.Launch.Group

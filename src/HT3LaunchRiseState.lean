import HT3LaunchRiseStack
import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A rise carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Rise.callerState {m : Mode} {h : Hash} {entry s x z y : MachineState}
    (r : Rise m h s x z y) (a : CallerState entry z) : CallerState entry y :=
  a.move r.stack_eq r.callerFrame

#print axioms Rise.callerState
end Alias29.U2752.HT3.Launch.Group

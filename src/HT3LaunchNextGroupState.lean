import HT3LaunchNextGroupStack
import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

After the 64 decision, the next group carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem NextGroup.callerState {m : Mode} {h : Hash} {entry s x z y : MachineState}
    (p : Prepared m h s x z) (n : NextGroup m h s x z y) (a : CallerState entry z) :
    CallerState entry y :=
  a.move (NextGroup.stack p n) n.callerFrame

#print axioms NextGroup.callerState
end Alias29.U2752.HT3.Launch.Group

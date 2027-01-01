import HT3LaunchBuiltStack
import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A four-tip run carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourRun.callerState {m : Mode} {h : Hash} {entry s u v : MachineState} {w : List Word}
    {j : Nat} {d : Addresses} {p : Nat} (a : Seeking m s u w (2*(2*j)))
    (b : FourRun m h s u v w j d p) (state : CallerState entry u) : CallerState entry v :=
  state.move (Built.stack_from_seek a b.toBuilt) b.callerFrame

#print axioms FourRun.callerState
end Alias29.U2752.HT3.Launch.Group

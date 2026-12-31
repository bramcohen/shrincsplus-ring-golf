import HT3WorkspaceFirst
import HT3LaunchInsertFrame2752
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The first insertion carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstInsertion.callerState {m : Mode} {h : Hash} {entry s u : MachineState}
    {seed : BitVec 128} {ra sp : Word} (ins : FirstInsertion m h s u)
    (r : Loaded m h seed ra sp s) (f : InsertFrame s u) (k : InsertKeep s u)
    (state : CallerState entry s) : CallerState entry u :=
  state.move k.stack (ins.callerFrame r f)

#print axioms FirstInsertion.callerState
end Alias29.U2752.HT3.Launch

import HT3WorkspaceFirst
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The fourth seek carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.callerState {m : Mode} {h : Hash} {entry s y : MachineState} {k : Nat}
    {seed : BitVec 128} {ra sp : Word} (tip : FourthSeek m h s y k)
    (r : Loaded m h seed ra sp s) (state : CallerState entry s) : CallerState entry y :=
  state.move tip.stack (tip.callerFrame r)

#print axioms FourthSeek.callerState
end Alias29.U2752.HT3.Launch

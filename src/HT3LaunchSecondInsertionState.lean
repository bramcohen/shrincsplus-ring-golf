import HT3WorkspaceFirst
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The second insertion carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.callerState {m : Mode} {h : Hash} {entry s v t u : MachineState}
    (b : SecondInsertion m h s v t u) (a : CallerState entry v) : CallerState entry u :=
  a.move (b.regs .x2 (by simp)) b.callerFrame

#print axioms SecondInsertion.callerState
end Alias29.U2752.HT3.Launch

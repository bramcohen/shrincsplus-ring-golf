import HT3WorkspaceGroup
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A group comparison carries the caller state of the launch forward, as long as the frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared.callerState {m : Mode} {entry x z : MachineState} {j : Nat} {l r : Word}
    (c : Compared m x z j l r) (hj : j ≤ 824) (a : CallerState entry x) :
    CallerState entry z :=
  a.move (c.regs .x2 (by decide)) (c.callerFrame hj)

#print axioms Compared.callerState
end Alias29.U2752.HT3.Launch.Group

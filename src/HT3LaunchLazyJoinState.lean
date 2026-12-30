import HT3WorkspaceFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A lazy join carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LazyJoin.callerState {m : Mode} {h : Hash} {entry s t u : MachineState} {j : Nat}
    {up d l r : Word} {n : Nat} (a : LazyJoin m h s t u (addr j) up d l r n) (hj : j ≤ 824)
    (slot : Group.slotOK d) (state : CallerState entry s) : CallerState entry u :=
  state.move (a.regs .x2 (by decide)) (a.callerFrame hj slot)

#print axioms LazyJoin.callerState
end Alias29.U2752.HT3.Launch

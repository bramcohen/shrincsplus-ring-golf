import HT3LaunchLazySavedFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A saved lazy search state carries the caller state of the launch forward, as long as its frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Saved.callerState {entry u t : MachineState} {a : Draw} (b : Saved u t a)
    (hj : a.j ≤ 824) (state : CallerState entry u) : CallerState entry t :=
  state.move (b.regs .x2 (by decide)) (b.callerFrame hj)

#print axioms Saved.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

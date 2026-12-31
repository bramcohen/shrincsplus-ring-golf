import HT3LaunchRetry2752
import HT3LaunchCallerDescend
import HT3LaunchDrainedState

/-! Statement and proofs; built by the lead before landing.

The 64 retry carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Retry.callerState {m : Mode} {entry s z y : MachineState} (r : Retry m s z y)
    (a : CallerState entry z) : CallerState entry y := by
  obtain ⟨p, q, _, _, first, _, _, drain, _, last⟩ := r.trace
  exact (drain.callerState (by decide) (a.descend first)).descend last

#print axioms Retry.callerState
end Alias29.U2752.HT3.Launch.Group

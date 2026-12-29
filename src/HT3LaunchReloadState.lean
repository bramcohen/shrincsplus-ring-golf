import HT3LaunchReload2752
import HT3LaunchCallerDescend
import HT3LaunchDrainedState

/-! Statement and proofs; built by the lead before landing.

A reload carries the caller state of the launch forward through its retry and its drain. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Reload.callerState {m : Mode} {entry s z y : MachineState} (b : Reload m s z y)
    (a : CallerState entry z) : CallerState entry y := by
  obtain ⟨p, q, _, retry, _, _, drain, _, last⟩ := b.trace
  obtain ⟨p1, q1, _, _, first, _, _, drain1, _, last1⟩ := retry.trace
  have inner : CallerState entry p :=
    (drain1.callerState (by decide) (a.descend first)).descend last1
  exact (drain.callerState (by decide) inner).descend last

#print axioms Reload.callerState
end Alias29.U2752.HT3.Launch.Group

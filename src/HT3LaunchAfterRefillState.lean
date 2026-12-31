import HT3LaunchRefillMatch2752
import HT3LaunchCompared256State
import HT3LaunchNextGroupState

/-! Statement and proofs; built by the lead before landing.

A refill that has matched carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.callerState {m : Mode} {h : Hash} {entry s x z t : MachineState} {i : Nat}
    (b : AfterRefill m h s x z t i) (a : CallerState entry z) : CallerState entry t := by
  rcases b.outcome with ⟨_, _, _, y, k, _, _, cmp⟩ | ⟨_, _, next⟩
  · exact cmp.callerState a
  · exact NextGroup.callerState b.source next a

#print axioms AfterRefill.callerState
end Alias29.U2752.HT3.Launch.Group

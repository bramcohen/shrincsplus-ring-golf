import HT3LaunchRefilled2752
import HT3LaunchRefilledState
import HT3LaunchNextGroupState

/-! Statement and proofs; built by the lead before landing.

A continued refill carries the caller state of the launch forward, whether it refilled or moved to the next group. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Continued.callerState {m : Mode} {h : Hash} {entry s x z y : MachineState} {i : Nat}
    (c : Continued m h s x z y i) (a : CallerState entry z) : CallerState entry y := by
  rcases c.outcome with ⟨_, k, _, f⟩ | ⟨_, _, n⟩
  · exact f.callerState a
  · exact NextGroup.callerState c.source n a

#print axioms Continued.callerState
end Alias29.U2752.HT3.Launch.Group

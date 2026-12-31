import HT3LaunchAfterAppend2752
import HT3LaunchReturn256State
import HT3LaunchPair128State
import HT3LaunchTipState

/-! Statement and proofs; built by the lead before landing.

An append after a refill carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterAppend.callerState {m : Mode} {h : Hash} {entry s x z t w : MachineState}
    {i k : Nat} (b : AfterAppend m h s x z t w i k) (state : CallerState entry t) :
    CallerState entry w := by
  rcases b.outcome with ⟨_, v, u, _, ret, pair⟩ | ⟨_, _, next, _, tip, _⟩
  · exact pair.callerState (ret.callerState state)
  · exact Tip.callerState next.toSeeking tip state

#print axioms AfterAppend.callerState
end Alias29.U2752.HT3.Launch.Group

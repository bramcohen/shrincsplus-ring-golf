import HT3LaunchCrossedTipState
import HT3LaunchPairAppendState
import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

An advance after an append carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.callerState {m : Mode} {h : Hash} {entry s x z y t f : MachineState}
    {i k j : Nat} (b : Advanced m h s x z y t f i k j) (state : CallerState entry t) :
    CallerState entry f := by
  rcases b.result with ⟨_, v, u, w, _, _, pair, out, _⟩ | ⟨_, _, _, u, _, cross, _, tip, _, _⟩
  · exact pair.appendState out.append state
  · exact Group.Crossed.tip_callerState cross tip state

#print axioms Advanced.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy

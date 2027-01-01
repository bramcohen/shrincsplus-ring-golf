import HT3LaunchAfterAppend2752
import HT3LaunchPairReturnStack
import HT3LaunchBuiltStack

/-! Statement and proofs; built by the lead before landing.

An append after a refill leaves the stack pointer where the refill left it. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterAppend.stack {m : Mode} {h : Hash} {s x z t w : MachineState} {i k : Nat}
    (b : AfterAppend m h s x z t w i k) : w.getReg .x2 = t.getReg .x2 := by
  rcases b.outcome with ⟨_, v, u, _, ret, pair⟩ | ⟨_, _, next, _, tip, _⟩
  · exact Pair128.stack ret pair
  · exact Built.stack_from_seek next.toSeeking tip.toBuilt

#print axioms AfterAppend.stack
end Alias29.U2752.HT3.Launch.Group

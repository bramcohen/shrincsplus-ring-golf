import HT3LaunchRefillMatch2752
import HT3LaunchRefilledStack
import HT3LaunchNextGroupState

/-! Statement and proofs; built by the lead before landing.

A refill that has matched leaves the stack pointer where the refill began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.stack {m : Mode} {h : Hash} {s x z t : MachineState} {i : Nat}
    (b : AfterRefill m h s x z t i) : t.getReg .x2 = z.getReg .x2 := by
  rcases b.outcome with ⟨_, _, _, y, k, _, _, cmp⟩ | ⟨_, _, next⟩
  · exact (cmp.result.regs .x2 (by decide)).trans (Refilled.stack b.source cmp.source)
  · exact NextGroup.stack b.source next

#print axioms AfterRefill.stack
end Alias29.U2752.HT3.Launch.Group

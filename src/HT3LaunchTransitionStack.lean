import HT3LaunchLazyExecute2752
import HT3LaunchLazyReturnedStack

/-! Statement and proofs; built by the lead before landing.

A lazy transition leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.stack {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw} {w : List Word}
    {k n p steps blocks : Nat} (b : Transition m h s u z a w k n p steps blocks) :
    z.getReg .x2 = u.getReg .x2 := by
  rcases b.result with ⟨_,_,exhausted,_⟩ | ⟨_,_,_,_,_,_,back⟩
  · exact exhausted.toSaved.regs .x2 (by decide)
  · exact back.stack

#print axioms Transition.stack
end Alias29.U2752.HT3.Launch.Group.Lazy

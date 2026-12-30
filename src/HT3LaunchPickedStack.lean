import HT3LaunchLazyPick2752
import HT3LaunchAppendedStack

/-! Statement and proofs; built by the lead before landing.

A picked child leaves the stack pointer where the ask began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Picked.stack {m : Mode} {h : Hash} {s u t : MachineState} {c : Nat → Nat} {a : Draw}
    {steps : Nat} (p : Picked m h s u t c a steps) : t.getReg .x2 = u.getReg .x2 := by
  obtain ⟨x, v, _, keep, filled, _⟩ := p.trace
  exact filled.append.stack.trans (keep.regs .x2 (by decide))

#print axioms Picked.stack
end Alias29.U2752.HT3.Launch.Group.Lazy

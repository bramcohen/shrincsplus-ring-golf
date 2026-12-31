import HT3LaunchLazyLoaded2752
import HT3LaunchBuiltStack
import HT3LaunchCrossedStack

/-! Statement and proofs; built by the lead before landing.

An advance after an append leaves the stack pointer where the append left it. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.stack {m : Mode} {h : Hash} {s x z y t f : MachineState} {i k j : Nat}
    (b : Advanced m h s x z y t f i k j) : f.getReg .x2 = t.getReg .x2 := by
  rcases b.result with ⟨_, v, u, c, _, _, _, out, _⟩ | ⟨_, _, _, u, _, cross, _, tip, _, _⟩
  · exact out.append.inserted.regs .x2 (by decide)
  · exact (Built.stack_from_seek cross.next tip.toBuilt).trans cross.stack

#print axioms Advanced.stack
end Alias29.U2752.HT3.Launch.Group.Lazy

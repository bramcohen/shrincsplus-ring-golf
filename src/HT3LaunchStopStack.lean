import HT3LaunchLazyDispatch2752

/-! Statement and proofs; built by the lead before landing.

A stopped lazy search leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Stop.stack {m : Mode} {h : Hash} {s u z : MachineState} {c : Nat → Nat} {a : Draw}
    {k steps : Nat} (b : Stop m h s u z c a k steps) : z.getReg .x2 = u.getReg .x2 := by
  rcases b.result with ⟨_,_,_,_,kept⟩ | ⟨_,_,exhausted⟩
  · exact kept.regs .x2 (by decide)
  · exact exhausted.toSaved.regs .x2 (by decide)

#print axioms Stop.stack
end Alias29.U2752.HT3.Launch.Group.Lazy

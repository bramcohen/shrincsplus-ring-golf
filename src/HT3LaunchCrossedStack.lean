import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

Crossing a left record to the right child leaves the stack pointer unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {s u v : MachineState} {w : List Word} {j : Nat} {l : Word}

theorem Crossed.stack (a : Crossed m s u v w j l) : v.getReg .x2 = u.getReg .x2 := by
  obtain ⟨x, _, zero, _, kept⟩ := a.trace
  exact (kept.regs .x2 (by decide)).trans (zero.regs .x2 (by decide))

#print axioms Crossed.stack
end Alias29.U2752.HT3.Launch.Group

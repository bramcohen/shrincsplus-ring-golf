import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The rise step leaves the stack pointer where the joined record put it. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Rise.stack_eq {m : Mode} {h : Hash} {s x z y : MachineState} (r : Rise m h s x z y) :
    y.getReg .x2 = z.getReg .x2 := by
  obtain ⟨f, join, _, up⟩ := r.trace
  exact (up.regs .x2 (by decide)).trans (join.inserted.regs .x2 (by decide))

#print axioms Rise.stack_eq
end Alias29.U2752.HT3.Launch.Group

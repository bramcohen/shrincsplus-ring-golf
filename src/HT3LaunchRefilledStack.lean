import HT3LaunchRefilled2752

/-! Statement and proofs; built by the lead before landing.

A refill leaves the stack pointer where the 64 decision left it, whatever the scan count. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refilled.stack {m : Mode} {h : Hash} {s x z y : MachineState} {k : Nat}
    (p : Prepared m h s x z) (r : Refilled m h s z y k) :
    y.getReg .x2 = z.getReg .x2 := by
  obtain ⟨o, t, u, v, j, _, _, d⟩ := p.trace
  obtain ⟨_, _, _, _, _, _, _, _, a⟩ := r.trace
  exact (a.live.regs .x2 (by decide)).trans (d.live.regs .x2 (by decide)).symm

#print axioms Refilled.stack
end Alias29.U2752.HT3.Launch.Group

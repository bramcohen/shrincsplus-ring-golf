import HT3LaunchReload2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After the 64 decision, the next group leaves the stack pointer where the decision left it. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem NextGroup.stack {m : Mode} {h : Hash} {s x z y : MachineState}
    (p : Prepared m h s x z) (n : NextGroup m h s x z y) :
    y.getReg .x2 = z.getReg .x2 := by
  obtain ⟨o, t, u, v, k, _, _, d⟩ := p.trace
  exact (n.live.regs .x2 (by decide)).trans (d.live.regs .x2 (by decide)).symm

#print axioms NextGroup.stack
end Alias29.U2752.HT3.Launch.Group

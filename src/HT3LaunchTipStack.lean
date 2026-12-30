import HT3LaunchGroupTip2752
import HT3LiveExitRegs

/-! Statement and proofs; built by the lead before landing.

A group tip leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Tip.stack {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word} {j : Nat}
    {d : Word} (a : Tip m h s u v w j d) : v.getReg .x2 = u.getReg .x2 := by
  obtain ⟨t, _, e, _, out⟩ := a.trace
  exact (out.live_regs .x2 (by decide)).trans (e.regs .x2 (by decide))

#print axioms Tip.stack
end Alias29.U2752.HT3.Launch.Group

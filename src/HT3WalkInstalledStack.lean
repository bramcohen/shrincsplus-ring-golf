import TopCall2752
import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The frame installer's exit leaves the stack pointer the leaf return left. -/
namespace Alias29.U2752.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem installed_stack {L u z : MachineState} (p : TopCall.Ports 0x5808 L u)
    (e : Frames.Exit 0x583c u z) : z.getReg .x2 = L.getReg .x2 :=
  (e.kept .x2 (by decide)).trans (p.regs .x2 (by decide))

#print axioms installed_stack
end Alias29.U2752.HT3

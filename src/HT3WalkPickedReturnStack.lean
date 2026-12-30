import HT3WalkPickedFinish

/-! Statement and proofs; built by the lead before landing.

A picked offer and its finishing return keep the stack pointer. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem picked_return_stack {T : Leaves} {s t u : MachineState} {a c : Tree}
    (h : RootOut 0x5808 T s t (.picked a c))
    (out : TopCall.Returned t u 0x1010 1 (a.val.setWidth 128, c.val.setWidth 128))
    (x2 : s.getReg .x2 = 0x18d0) : u.getReg .x2 = 0x18d0 := by
  obtain ⟨-, regs, -, -⟩ := h
  rw [out.regs .x2 (by decide), regs .x2 (by decide)]
  exact x2

#print axioms picked_return_stack
end Alias29.U2752.Top.Mem

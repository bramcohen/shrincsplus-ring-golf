import Top2752ScanTipBatch

/-! Statement and proofs; built by the lead before landing.

A finished tip batch leaves the stack pointer unchanged. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem tip_stack {s t : MachineState} {T : Leaves} {j : Nat} {H H' : Heap}
    (h : TipDone s T 0x5808 j H t H') : t.getReg .x2 = s.getReg .x2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, regs, -⟩ := h
  exact regs .x2 (by decide)

#print axioms tip_stack
end Alias29.U2752.Top.Mem

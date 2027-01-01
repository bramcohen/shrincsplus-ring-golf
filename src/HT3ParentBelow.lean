import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent step keeps every word below the heap, so the words below the heap are those of the state before the step. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.below {u w : MachineState} (p : Parent u w) : BelowHeap u w := by
  intro q hx
  apply p.keep <;> rintro rfl <;> exact absurd hx (by first | decide | decide +kernel)

#print axioms Parent.below
end Alias29.U2752.HT3.FirstEntry

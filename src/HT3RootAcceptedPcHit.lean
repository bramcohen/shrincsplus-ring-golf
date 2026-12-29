import HT3RootReturn2752

/-! Statement and proofs; built by the lead before landing.

An accepted root scan returns to the signer entry address 0x1010 with a nonzero status. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Accepted.pc_hit {s t : MachineState} {m n i j : Nat}
    (out : Accepted s t 0x1010 m n i j) : t.pc = 0x1010 ∧ t.getReg .x10 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [out.pc]; decide
  · rw [out.flag]; decide

#print axioms Accepted.pc_hit
end Alias29.U2752.HT3.Root

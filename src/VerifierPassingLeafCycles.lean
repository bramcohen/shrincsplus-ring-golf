import VerifierLeaf2752

/-! Statement and proofs; built by the lead before landing.

The cycles of the cost of the completed leaf of each layer are at least 130 times the number of leaf
blocks, so that the subtraction of the 130-cycle HASH rounds from the cycles is exact in the natural
numbers. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open VerifyPlan (candidate)
set_option autoImplicit false

theorem cost_cycles_ge : ∀ l : Fin 4, 130 * candidate.leaf l ≤ (cost l).cycles := by
  decide +kernel

#print axioms cost_cycles_ge
end Alias29.U2752.Verifier.Leaf

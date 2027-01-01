import LowerLeafRound

/-! Statement and proofs; built by the lead before landing.

A mark of the lower buffer, with an offset of at most 16 bytes, is unaffected by the round at a later index, for either flag: it is above the packet window and strictly below the later mark. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

theorem mark_unaffected_before (l : Layer) (flag : Word) {i j : Nat} (hi : i < 1134) (hij : i < j)
    (p : Word) (hp : p.toNat ≤ 16) : unaffected l flag j (markAddr l i + p) := by
  have := (buf_range l).1
  refine ⟨Or.inr (Or.inl ?_), fun _ => Or.inl ?_⟩ <;> rw [mark_nat l hi p hp] <;> omega

#print axioms mark_unaffected_before
end Alias29.U2752.LowerLeaf

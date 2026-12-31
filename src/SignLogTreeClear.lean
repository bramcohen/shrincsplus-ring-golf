import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

Every instruction address of the HT3 tree, from 0x5808 up to 0x71a0, is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

private theorem changed_apart : ∀ i ∈ changed, i < 4610 ∨ 6248 ≤ i := by
  decide +kernel

theorem clear_tree {pc : Word} (lo : 0x5808 ≤ pc.toNat) (hi : pc.toNat < 0x71a0) : Clear pc := by
  unfold Clear idx
  refine ⟨by omega, fun mem => ?_⟩
  have := changed_apart _ mem
  omega

#print axioms clear_tree
end Alias29.U2752.SignerLog

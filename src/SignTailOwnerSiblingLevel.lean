import SignPathStrip

/-! Statement and proofs; built by the lead before landing.

Verifier slot `j` of the owner climb is the physical sibling of level `j`. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Lower (Pairs)
set_option autoImplicit false

theorem owner_sibling_level (k : Fin 4) (r : Nat) (ps : Pairs) (s : MachineState) {j : Nat}
    (hj : j < OwnerPath.height (owner k)) :
    ownerNode k r ps s (OwnerPath.height (owner k) - 1 - j) =
      words s (OwnerPath.sibling r j ps) := by
  unfold ownerNode
  have e : OwnerPath.top (owner k) - (OwnerPath.height (owner k) - 1 - j) = j := by
    unfold OwnerPath.height at hj ⊢
    omega
  rw [e]

#print axioms owner_sibling_level
end Alias29.U2752.Signer.Scan.PathWire

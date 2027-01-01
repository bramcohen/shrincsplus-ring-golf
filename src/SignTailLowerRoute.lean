import SignLowerPick
import HypertreeLeafAnswer

/-! Statement and proofs; built by the lead before landing.

The signer's lower route is the verifier's leaf index on the matching row. -/
namespace Alias29.U2752.Signer.Scan.Lower
set_option autoImplicit false

theorem route_index (l : Layer) (r : Nat) (h : r < limit l) :
    Alias29.U2752.LeafAnswer.index (byLayer l (2 : Fin 4) 1 0) r = route l r := by
  cases l <;>
    simp [Alias29.U2752.LeafAnswer.index, byLayer, limit, route, Cycles.deep] at h ⊢ <;>
    (try split_ifs) <;>
    omega

#print axioms route_index
end Alias29.U2752.Signer.Scan.Lower

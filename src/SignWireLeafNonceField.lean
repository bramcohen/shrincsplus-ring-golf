import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

The four leaf nonces sit at positions 134 to 137 of the signature field list. -/
namespace Alias29.U2752.Wire
set_option autoImplicit false
set_option maxRecDepth 8000

theorem leaf_nonce_field {k : Fin 4} (sig : Sig2752 k) (j : Fin 4) :
    (fields sig).getD (134 + j.val) 0 = (sig.leafNonce j).val := by
  unfold fields
  simp only [List.getD_eq_getElem?_getD]
  rw [show 134 + j.val = (j.val + 131 + 1) + 1 + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
    show j.val + 131 + 1 - 131 = j.val + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact j.isLt), List.getElem?_ofFn]
  simp only [j.isLt, dite_true, Option.getD_some]

#print axioms leaf_nonce_field
end Alias29.U2752.Wire

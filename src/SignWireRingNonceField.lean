import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

The ring nonce sits at position 138 of the signature field list. -/
namespace Alias29.U2752.Wire
set_option autoImplicit false
set_option maxRecDepth 8000

theorem ring_nonce_field {k : Fin 4} (sig : Sig2752 k) :
    (fields sig).getD 138 0 = sig.ringNonce.val := by
  unfold fields
  simp only [List.getD_eq_getElem?_getD]
  rw [show 138 = (131 + 4 + 1) + 1 + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
    show 131 + 4 + 1 - 131 = (4 + 0) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn,
    show 4 + 0 - 4 = 0 by omega]
  simp

#print axioms ring_nonce_field
end Alias29.U2752.Wire

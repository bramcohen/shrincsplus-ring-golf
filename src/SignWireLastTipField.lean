import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

The last tip sits at position 133 of the signature field list. -/
namespace Alias29.U2752.Wire
set_option autoImplicit false
set_option maxRecDepth 8000

theorem last_tip_field {k : Fin 4} (sig : Sig2752 k) :
    (fields sig).getD 133 0 = sig.lastTip.val := by
  unfold fields
  simp only [List.getD_eq_getElem?_getD]
  rw [show 133 = 131 + 1 + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn]
  simp

#print axioms last_tip_field
end Alias29.U2752.Wire

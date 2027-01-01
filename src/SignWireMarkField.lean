import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

The mark fields sit at positions 2 to 132 of the signature field list. -/
namespace Alias29.U2752.Wire
set_option autoImplicit false
set_option maxRecDepth 8000

theorem mark_field {k : Fin 4} (sig : Sig2752 k) (j : Fin 131) :
    (fields sig).getD (2 + j.val) 0 = (sig.marks j).val := by
  unfold fields
  simp only [List.getD_eq_getElem?_getD]
  rw [show 2 + j.val = (j.val) + 1 + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.isLt)]
  rw [List.getElem?_ofFn]
  simp only [j.isLt, dite_true, Option.getD_some]

#print axioms mark_field
end Alias29.U2752.Wire

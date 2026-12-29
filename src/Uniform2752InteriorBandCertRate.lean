import Uniform2752InteriorBandFlagRate

/-! Read the selected allowances and the corresponding charges
from a single certificate. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

theorem lookup_range {α : Type} (d : α) (g : ℕ → α) {t n : ℕ} (h : t < n) :
    ((List.range n).map g).getD t d = g t := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

variable {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {sel : List (List ℕ)} {t f : ℕ}

theorem Cert.covers (h : Cert K P I sel) (shape : P.shape.length = 8)
    (ht : t < 36) (hf : f < 8) :
    (sel.getD t zero10).length = 10 ∧ ∀ i,
    (entry K P I (sel.take t) t f).1.getD i 0 ≤ (sel.getD t zero10).getD i 0 := by
  rw [h.2 t ht,per_map,List.map_map]
  have spec := zmax_spec (((List.range 8).map ((·.1) ∘ entry K P I (sel.take t) t))) (by
    intro v hv
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
    exact entry_len K P I _ shape t g)
  exact ⟨spec.1,spec.2 _ (List.mem_map.mpr ⟨f,List.mem_range.mpr hf,rfl⟩)⟩

theorem Cert.charge (h : Cert K P I sel) (ht : t < 44) (hf : f < 8) :
    ((rates K P I).slots.getD t []).getD f (0,0) = (entry K P I (sel.take t) t f).2 := by
  rw [rates_of_cert h]
  simp only [finish,lookup_range _ _ ht,per_map,List.map_map,lookup_range _ _ hf,
    Function.comp_apply]

#print axioms Cert.covers
#print axioms Cert.charge
end Uniform2752InteriorBandRates

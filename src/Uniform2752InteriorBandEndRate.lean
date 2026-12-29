import Uniform2752InteriorBandLateRate
import Uniform2752InteriorBandPairRate

/-! The last slots charge the first two dates separately from
the complete subtree. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.EndTree
set_option autoImplicit false

theorem late_price (K : Consts) (hd : 0 < K.unit) (hc : 0 < K.cost)
    (t x y : ℕ) (tail : List ℕ) (hr : 0 < vmax tail) :
    (x : ℚ) / K.unit + (y : ℚ) / K.unit + fee (44-t) (vmax tail / (K.unit:ℚ)) ≤
      ((lastFew K t (x :: y :: tail)).2.1 : ℚ) / K.cost := by
  have a := scaled (x+y) (x+y) K.unit K.cost hd hc le_rfl
  rw [Nat.cast_add,add_div] at a
  have b := fee_le K.cost K.unit (44-t) (vmax tail) hc hd hr
  unfold lastFew
  dsimp only
  rw [Nat.cast_add,add_div,add_comm]
  simpa using add_le_add b a

theorem tail_site (K : Consts) (I : Inputs) (sel : List (List ℕ)) (t f i : ℕ)
    (after : I.j ≤ t) (hi : i < 8) (hs : t + 2 + i < 46) :
    site K I sel (t + 2 + i) (t/4) f false ≤ vmax ((window K I sel t f).drop 2) := by
  rw [Nat.add_assoc,← window_at K I sel t f (2+i) (by rw [if_neg (by omega)]; omega)]
  have h : 2+i < (window K I sel t f).length := by
    simp only [window,List.length_map,List.length_range,if_neg (not_lt.mpr after)]
    omega
  rw [List.getD_eq_getElem _ _ h]
  apply le_vmax
  have lt : i < ((window K I sel t f).drop 2).length := by rw [List.length_drop]; omega
  have mem := List.getElem_mem lt
  rw [List.getElem_drop] at mem
  exact mem

#print axioms late_price
#print axioms tail_site
end Uniform2752InteriorBandRates

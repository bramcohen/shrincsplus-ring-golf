import Uniform2752InteriorBandLateWindow
import Uniform2752InteriorBandOrdinaryRate

/-! The slot charge covers the last subtree and the two
singleton dates at the rates used by the physical bill. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.EndTree
set_option autoImplicit false

theorem Cert.late {K : Consts} {R : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {t f : ℕ} (h : Cert K R I v) (pos : Positive K I)
    (hd : 0 < K.unit) (hc : 0 < K.cost)
    (after : I.j < t) (late : 36 ≤ t) (ht : t < 44) (hf : f < 8)
    (cap : (slotAt (rates K R I) t f).2 ≤ K.unit) :
    let w := window K I (v.take t) t f
    let r := vmax (w.drop 2)
    let x := site K I (v.take t) t (t/4) f false
    let y := site K I (v.take t) (t+1) (t/4) f false
    0 < r ∧ r ≤ K.unit ∧
      (x : ℚ) / K.unit + (y : ℚ) / K.unit + fee (44-t) (r / (K.unit:ℚ)) ≤
        ((slotAt (rates K R I) t f).1 : ℚ) / K.cost := by
  have he := h.charge ht hf
  simp only [entry,if_neg after.ne',if_neg (not_lt.mpr after.le),
    if_neg (show ¬ t ≤ 35 by omega)] at he
  unfold slotAt at cap ⊢
  rw [he] at cap ⊢
  have hp := positive_tail pos (v.take t) t f after.le late ht
  refine ⟨hp,(drop_vmax _ _).trans cap,?_⟩
  have eq := congrArg (fun w => ((lastFew K t w).2.1 : ℚ) / K.cost)
    (window_pair K I (v.take t) t f ht)
  exact (late_price K hd hc _ _ _ _ hp).trans_eq eq.symm

#print axioms Cert.late
end Uniform2752InteriorBandRates

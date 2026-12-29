import Uniform2752InteriorBandAdjustCap
import Uniform2752InteriorBandRoundedCost

/-! Read an ordinary slot price and its shared outgoing allowances
from the same certificate. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
noncomputable section
set_option autoImplicit false

def slotAt (r : Rates) (t f : ℕ) := (r.slots.getD t []).getD f (0,0)

structure Aligned (K : Consts) (R : Uniform2752InteriorBandPrice.Consts) : Prop where
  shape : R.shape.length = 8
  cost : R.cost = K.cost
  unit : R.unit = K.unit
  alpha : R.alpha = K.alpha
  small : K.u ≤ K.unit
  floor : 0 < K.u
  weight : 0 < R.weight
  denom : 0 < R.unit

variable {K : Consts} {R : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {t f : ℕ}

theorem Cert.ordinary (h : Cert K R I v) (a : Aligned K R)
    (after : I.j < t) (ht : t < 36) (hf : f < 8)
    (cap : (slotAt (rates K R I) t f).2 ≤ K.unit) :
    let w := window K I (v.take t) t f
    let y := adjusted K w
    let T := I.tariffOf (I.cover.getD t 0)
    w.length = 10 ∧ y.length = 10 ∧ (∀ i, (y.drop 2).getD i 0 ≤ R.unit) ∧
      0 < Fees.numerator R T y ∧
      Fees.H R T y = ((slotAt (rates K R I) t f).1 : ℚ) / K.cost ∧
      ∀ i, Fees.alpha R T y i ≤ ((v.getD t zero10).getD i 0 : ℚ) / K.alpha := by
  have len : (window K I (v.take t) t f).length = 10 := by
    simp only [window,List.length_map,List.length_range,if_neg (not_lt.mpr after.le)]
    omega
  have cover := (h.covers a.shape ht hf).2
  have he := h.charge (t := t) (by omega) hf
  simp only [entry,if_neg after.ne',if_neg (not_lt.mpr after.le),
    if_pos (show t ≤ 35 by omega)] at cover he
  unfold slotAt at cap ⊢
  rw [he] at cap ⊢
  refine ⟨len,adjusted_len K _ len,?_,adjusted_pos K _ len a.floor R a.weight a.denom _,?_,?_⟩
  · rw [a.unit]
    exact adjusted_cap K _ a.small cap
  · unfold Fees.H
    rw [a.cost]
  intro i
  unfold Fees.alpha
  rw [a.alpha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cover i)) (by positivity)

#print axioms Cert.ordinary
end
end Uniform2752InteriorBandRates

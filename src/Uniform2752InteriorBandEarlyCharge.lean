import Uniform2752InteriorBandEarlySel
import Uniform2752InteriorBandOrdinaryRate

/-! With the shared donor vector, the actual early slot fee
pays the selection sum for every prescribed subset. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem early_charge {t : Slot} (diff : t ≠ L.first)
    {D O : ι} (distinct : D ≠ O)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (empty : L.markers t = ∅)
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    {K : Consts} {R : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {f : ℕ} (h : Cert K R I v) (ok : Positive K I)
    (a : Aligned K R) (even : 2 * (K.alpha/2) = K.alpha) (hc : 0 < K.cost)
    (pre : t.val < I.j) (ht : t.val < 36) (hf : f < 8)
    (cd : L.cost t P {D} ≤ (site K I (v.take t.val) t.val (t.val/4) f false : ℚ) / K.unit)
    (co : L.cost t P {O} ≤ (site K I (v.take t.val) (t.val+1) (t.val/4) f false : ℚ) / K.unit)
    (ad : ((v.getD t.val zero10).getD 0 0 : ℚ) / K.alpha ≤ L.donor D)
    (ao : ((v.getD t.val zero10).getD 1 0 : ℚ) / K.alpha ≤ L.donor O)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      ((slotAt (rates K R I) t.val f).1 : ℚ) / K.cost * ∏ z ∈ J, L.donor z := by
  have he := h.charge (t := t.val) (by omega) hf
  have cover := (h.covers a.shape ht hf).2
  simp only [entry,if_neg pre.ne,if_pos pre,window,show t.val+2-t.val = 2 by omega] at he cover
  rw [slotAt,he]
  refine L.early_sel diff distinct d o empty P pos even ok.alpha
    (a.floor.trans_le a.small) hc _ _ (live_next ok _ _ _ _) cd co ?_ ?_ J
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cover 0)) (by positivity)).trans ad
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cover 1)) (by positivity)).trans ao

#print axioms early_charge
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout

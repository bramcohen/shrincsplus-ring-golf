import Uniform2752InteriorBandPricedSel
import Uniform2752InteriorBandOrdinaryRate

/-! The charged ordinary slot pays the physical selection sum.
The inputs are the individual dates and the shared donor vector. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Sieve.Later Sieve.Columns.Fanout Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] (L : Layout ι)

open Uniform2752InteriorBandRates hiding Consts Rates

theorem ordinary_paid {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Consts) (R : Transform.Rates) (m : Transform.Matched K R) (q c : ℕ)
    (check : Words.complete K q c = true)
    (fam : L.markers t = family k S (polynomial K q c))
    (same : ∀ A ∈ L.markers t, L.coeff t A =
      Sieve.Later.coeff K.weight (polynomial K q c) (shape k A))
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    {B : Uniform2752InteriorBandRates.Consts} {I : Inputs} {v : List (List ℕ)} {f : ℕ}
    (h : Cert B R I v) (a : Aligned B R)
    (after : I.j < t.val) (ht : t.val < 36) (hf : f < 8)
    (table : I.tariffOf (I.cover.getD t.val 0) = tariff K q c)
    (cap : (slotAt (rates B R I) t.val f).2 ≤ B.unit)
    (cd : L.cost t P {D} ≤ (site B I (v.take t.val) t.val (t.val/4) f false : ℚ) / B.unit)
    (co : L.cost t P {O} ≤ (site B I (v.take t.val) (t.val+1) (t.val/4) f false : ℚ) / B.unit)
    (pay : ∀ x ∈ S, P x / 2048 ≤
      (site B I (v.take t.val) (t.val+(2+(k x).1.val)) (t.val/4) f false : ℚ) / B.unit)
    (ad : ((v.getD t.val zero10).getD 0 0 : ℚ) / B.alpha ≤ L.donor D)
    (ao : ((v.getD t.val zero10).getD 1 0 : ℚ) / B.alpha ≤ L.donor O)
    (am : ∀ x ∈ S, ((v.getD t.val zero10).getD (2+(kind (k x)).val) 0 : ℚ) / B.alpha ≤ L.donor x)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      ((slotAt (rates B R I) t.val f).1 : ℚ) / B.cost * ∏ z ∈ J, L.donor z := by
  have cert := h.ordinary a after ht hf cap
  dsimp only at cert
  rw [table] at cert
  obtain ⟨len,yl,small,positive,eq,cover⟩ := cert
  rw [← eq]
  refine L.priced_sel diff distinct hd ho d o k validAt inj K R m q c check fam same P pos _
    yl small positive ?_ ?_ ?_ ((cover 0).trans ad) ((cover 1).trans ao)
    (fun x hx => (cover _).trans (am x hx)) J
  · rw [first_adjusted _ _ len _ (by decide),window_at _ _ _ _ _ _ (by split <;> omega),a.unit]
    exact cd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity))
  · rw [first_adjusted _ _ len _ (by decide),window_at _ _ _ _ _ _ (by split <;> omega),a.unit]
    exact co.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity))
  intro x hx
  have bound := marker_adjusted B _ len _ (validAt x hx)
  rw [window_at _ _ _ _ _ _ (by split <;> omega)] at bound
  rw [Fees.price,m.unit,a.unit]
  exact (pay x hx).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))

#print axioms ordinary_paid
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout

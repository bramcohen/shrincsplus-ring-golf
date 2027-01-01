import Uniform2752InteriorJointOuterWindows
import Uniform2752InteriorBandPricedSel
import Uniform2752InteriorBandAdjustCap

/-! JointMiddleSlot2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates Sieve.Later Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff (tariff)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
variable {K : Consts} {R : Transform.Rates} {I : Inputs}
    {v : List (List ℕ)} {t : Slot} {B : Uniform2752InteriorBandTariff.Consts}

theorem middleSlot (h : Cert K R I v) (pos : Positive K I) (f : Fin 8)
    (post : I.j < t.val) (early : t.val ≤ 35)
    (m : Transform.Matched B R) (q c : ℕ)
    (rate : I.tariffOf (I.cover.getD t.val 0) = tariff B q c)
    (unit : K.unit = R.unit) (cost : K.cost = R.cost) (alpha : K.alpha = R.alpha)
    (scale : K.unit = 2048*K.u)
    (cap : vmax (window K I (v.take t.val) t.val f.val) ≤ K.unit) :
    let W := window K I (v.take t.val) t.val f.val
    let Y := adjusted K W
    let T := tariff B q c
    Y.length = 10 ∧ (∀ i, (Y.drop 2).getD i 0 ≤ R.unit) ∧ 0 < Fees.numerator R T Y ∧
    ((readSlot K R I t f).fee : ℚ)/K.cost = Fees.H R T Y ∧
    (∀ i, Fees.alpha R T Y i ≤ ((v.getD t.val zero10).getD i 0 : ℚ)/K.alpha) ∧
    (∀ i < 2, (W.getD i 0 : ℚ)/K.unit ≤ (Y.getD i 0 : ℚ)/R.unit) ∧
    ∀ k : Key, Grid.valid k →
      (slotSite K I v t f (t.val+2+k.1.val) : ℚ)/K.u/2048 ≤
        Fees.price B.unit (Y.drop 2) (kind k) := by
  intro W Y T
  have len : W.length = 10 := by
    simp only [W,window,List.length_map,List.length_range,if_neg (not_lt.mpr post.le)]
    omega
  have step : Uniform2752InteriorBandRates.entry K R I (v.take t.val) t.val f.val =
      ((Uniform2752InteriorBandPrice.price R T Y).1,(Uniform2752InteriorBandPrice.price R T Y).2,vmax W) := by
    simp only [Uniform2752InteriorBandRates.entry,if_neg post.ne',if_neg (not_lt.mpr post.le),if_pos early,rate]
    rfl
  refine ⟨adjusted_len K W len,?_,adjusted_pos K W len pos.scale R m.w m.d T,?_,?_,?_,?_⟩
  · intro i
    rw [← unit]
    exact adjusted_cap K W (by omega) cap i
  · unfold readSlot
    rw [h.charge t.isLt f.isLt,step,cost]
    rfl
  · intro i
    have le := (h.covers m.eight (show t.val < 36 by omega) f.isLt).2 i
    rw [step] at le
    rw [alpha]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)
  · intro i hi
    rw [unit]
    unfold Y
    rw [first_adjusted K W len i hi]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)
  intro k hk
  have le := marker_adjusted K W len k hk
  unfold W at le
  rw [window_at K I (v.take t.val) t.val f.val (2+k.1.val)
    (by rw [if_neg (not_lt.mpr post.le)]; omega)] at le
  unfold Fees.price slotSite
  rw [m.unit,← unit,scale,Nat.cast_mul,Nat.cast_ofNat,Nat.add_assoc t.val 2 k.1.val]
  have div (x u : ℚ) : x / u / 2048 = x / (2048*u) := by simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)

#print axioms middleSlot
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout

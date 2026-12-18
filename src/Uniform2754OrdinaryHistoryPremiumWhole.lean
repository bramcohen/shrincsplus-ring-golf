import Uniform2754OrdinaryHistoryPremiumExit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

def cheapLayers (C : Costs) (cut : ℕ) (z : ℚ) : Rates := fun k i =>
  let n := i.val+1
  if n ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    Load.unitCap k * cheapRaw (Event.width k) cut z d (C k n d)
    else 0

theorem cheapWhole (C : Costs) (p : priced C) (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
    smallBill deepRate ≤ tableCost (cheapLayers C cut z) + tableCost otherLayers := by
  rw [←tablePlus]
  apply tableMono
  intro k i
  unfold cheapLayers otherLayers
  dsimp only
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,tiny k _ low,add_zero,le_refl]
  rw [if_neg low,if_neg low,←sum_add_distrib]
  unfold deepRate
  apply sum_le_sum
  intro j _
  by_cases h : covers j
  · rw [dif_pos h,if_pos h,add_zero]
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    have e : j.val = 28+d.val := by dsimp [d]; unfold covers at h;omega
    have lo : 3 ≤ i.val+1 := by omega
    have hi : i.val+1 ≤ 28 := by omega
    obtain ⟨nn,check⟩ := p k _ lo hi d
    exact (show occurrenceCost (deepAt j.val) k (i.val+1) =
      occurrenceCost (deepAt (28+d.val)) k (i.val+1) by rw [e]).le.trans
        ((costReplay k _ d (capped (C k (i.val+1) d)) (cappedLow nn)
          (capRows (Discount.fromPrices k _ d _ lo hi check))).trans
            (mul_le_mul_of_nonneg_left (cheapBound (widthOK k)
              (by rw [Fintype.card_fin];exact hi) cut hz d _) (Load.capPos k)))
  rw [dif_neg h,if_neg h,zero_add]

theorem cheapPooled (choose : Guide) (cut : ℕ) {z x y : ℚ} (hz : 1 ≤ z)
    (new : tableCost (cheapLayers (bucketComputed choose) cut z) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y)/10^6 := by
  rw [add_div]
  exact (cheapWhole _ (bucketComputedPrices choose) cut hz).trans (add_le_add new rest)

#print axioms cheapWhole
#print axioms cheapPooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754

import Uniform2754OrdinaryHistoryOmitRaw
import Uniform2754OrdinaryHistoryOmitRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
section
open Contacts Batch Finset Paired.History2754Arrival
open scoped Classical
def commonTotal := tableCost (fun t _ => Load.unitCap t)

def listTotal := ((List.finRange 3).map fun t =>
  ((List.finRange 28).map fun i => Load.commonPrice t i * Load.unitCap t).sum).sum

theorem listCommon : commonTotal = listTotal := by
  unfold commonTotal tableCost listTotal
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]

theorem commonUpper : commonTotal ≤ 1574*10^30 := by
  rw [listCommon]
  decide +kernel

def errorRate (k : ℕ) (z : ℚ) : Rates := fun t _ => Load.unitCap t * (4*surcharge 7 k z)

theorem errorCost (k : ℕ) (z : ℚ) :
    tableCost (errorRate k z) = commonTotal * (4*surcharge 7 k z) := by
  unfold errorRate commonTotal tableCost
  simp only [sum_mul,mul_assoc]

theorem error26 : tableCost (errorRate 26 1664) ≤ (123:ℚ)/1000/10^6 := by
  rw [errorCost,surcharge]
  have p : 0 ≤ err 26 1664 := errPos (by norm_num)
  apply (mul_le_mul_of_nonneg_right commonUpper (by positivity)).trans
  norm_num
  linarith [err26]

theorem error27 : tableCost (errorRate 27 3456) ≤ (1:ℚ)/19000/10^6 := by
  rw [errorCost,surcharge]
  have p : 0 ≤ err 27 3456 := errPos (by norm_num)
  apply (mul_le_mul_of_nonneg_right commonUpper (by positivity)).trans
  norm_num
  linarith [err27]

#print axioms commonUpper
#print axioms error26
#print axioms error27
end

open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
def keptLayers (C : Costs) (cut : ℕ) : Rates := fun k i =>
  let n := i.val+1
  if n ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    Load.unitCap k * rawKept (Event.width k) cut d (C k n d)
    else 0

theorem fourCovers : (univ.filter covers).card = 4 := by
  have e : univ.filter covers = ({28,29,30,31} : Finset (Fin 44)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,covers,mem_insert,mem_singleton]
    omega
  rw [e]
  decide +kernel

theorem splitCharge (t : Fin 3) (i : Fin 28) (cut : ℕ) (z : ℚ) :
    errorRate cut z t i =
      ∑ j : Fin 44, if covers j then Load.unitCap t * surcharge 7 cut z else 0 := by
  rw [←sum_filter,sum_const,fourCovers,nsmul_eq_mul,errorRate]
  push_cast
  ring

theorem retainedWhole (C : Costs) (p : priced C) (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
    smallBill deepRate ≤ tableCost (keptLayers C cut) + tableCost otherLayers + tableCost (errorRate cut z) := by
  rw [←tablePlus,←tablePlus]
  apply tableMono
  intro k i
  unfold keptLayers otherLayers
  dsimp only
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,tiny k _ low,add_zero]
    have p : 0 ≤ surcharge 7 cut z := mul_nonneg (by positivity) (errPos hz)
    exact le_add_of_nonneg_right (mul_nonneg (Load.capPos k) (mul_nonneg (by norm_num) p))
  rw [if_neg low,if_neg low,splitCharge,←sum_add_distrib,←sum_add_distrib]
  unfold deepRate
  apply sum_le_sum
  intro j _
  by_cases h : covers j
  · rw [dif_pos h,if_pos h,if_pos h,add_zero,←mul_add]
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    have e : j.val = 28+d.val := by dsimp [d]; unfold covers at h;omega
    have lo : 3 ≤ i.val+1 := by omega
    have hi : i.val+1 ≤ 28 := by omega
    obtain ⟨nn,check⟩ := p k _ lo hi d
    exact (show occurrenceCost (deepAt j.val) k (i.val+1) =
      occurrenceCost (deepAt (28+d.val)) k (i.val+1) by rw [e]).le.trans
        ((costReplay k _ d (limitedRow (C k (i.val+1) d)) (limitedLow nn)
          (unitRows (Discount.fromPrices k _ d _ lo hi check))).trans
            (mul_le_mul_of_nonneg_left (omitRaw (widthOK k)
              (by rw [Fintype.card_fin];exact hi) cut hz d _) (Load.capPos k)))
  rw [dif_neg h,if_neg h,if_neg h,zero_add,add_zero]

theorem retained26 (choose : Guide) {x y : ℚ}
    (new : tableCost (keptLayers (bucketComputed choose) 26) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+123/1000)/10^6 := by
  rw [add_div,add_div]
  exact (retainedWhole _ (bucketComputedPrices choose) 26 (by norm_num : (1:ℚ) ≤ 1664)).trans
    (add_le_add (add_le_add new rest) error26)

theorem retained27 (choose : Guide) {x y : ℚ}
    (new : tableCost (keptLayers (bucketComputed choose) 27) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+1/19000)/10^6 := by
  rw [add_div,add_div]
  exact (retainedWhole _ (bucketComputedPrices choose) 27 (by norm_num : (1:ℚ) ≤ 3456)).trans
    (add_le_add (add_le_add new rest) error27)

#print axioms retained26
#print axioms retained27

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754

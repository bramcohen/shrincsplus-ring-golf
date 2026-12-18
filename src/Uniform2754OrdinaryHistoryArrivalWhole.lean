import Uniform2754OrdinaryHistoryArrivalMaximum
import Uniform2754OrdinaryHistoryBucketWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

def clippedLayers (C : Costs) (cut : ℕ) (z : ℚ) : Rates := fun k i =>
  let n := i.val+1
  if n ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    let Y := maskedExit (Event.width k) d (costRows (Event.width k) (C k n d))
    Load.unitCap k * clipped (Event.width k) 7 Y cut z (maximum 7 Y)
    else 0

theorem clippedWhole (C : Costs) (p : priced C) (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
    smallBill deepRate ≤ tableCost (clippedLayers C cut z) + tableCost otherLayers := by
  apply (wholeBill C p).trans
  apply add_le_add _ le_rfl
  apply tableMono
  intro k i
  unfold fourLayers clippedLayers
  dsimp only
  split
  · exact le_rfl
  apply sum_le_sum
  intro j _
  split
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    exact clippedBound cut hz (widthOK k) (by rw [Fintype.card_fin];omega) 7 _
  exact le_rfl

theorem clippedPooled (choose : Guide) (cut : ℕ) {z x y : ℚ} (hz : 1 ≤ z)
    (new : tableCost (clippedLayers (bucketComputed choose) cut z) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y)/10^6 := by
  rw [add_div]
  exact (clippedWhole _ (bucketComputedPrices choose) cut hz).trans (add_le_add new rest)

#print axioms clippedWhole
#print axioms clippedPooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754

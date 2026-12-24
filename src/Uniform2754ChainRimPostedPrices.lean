import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

/-- The posted table of the computed net costs at cut 26 is bounded by the
sum of the per-band amounts. -/
theorem postedPrices {choose : Guide} {Y : Band → Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) :
    tableCost (posted (netComputed choose) 26) ≤ (∑ j, amount Y E j) / 10^6 := by
  refine (collectBill _ _).trans ?_
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j.val < 3
  · rw [amount, if_pos hj, mul_div_cancel_right₀ _ (by norm_num)]
    exact Cohorts.directPrice choose hj (Y j) (plain j hj)
  · rw [amount, if_neg hj, mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ (not_lt.mp hj) _ (splitLoss due j)

#print axioms postedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

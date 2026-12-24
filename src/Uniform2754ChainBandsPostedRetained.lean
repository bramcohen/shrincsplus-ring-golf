import Uniform2754ChainBandsPosted
import Uniform2754ChainRimLedger

/-! UNTESTED. The per-band receipts of the retained ledger bound the posted
table at cut 26, which is the shape of the `four` hypothesis of the top
theorems. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

theorem posted_le_retained {choose : Guide} {Y : Band → Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) :
    tableCost (posted (netComputed choose) 26) ≤ (∑ j, amount Y E j)/10^6 := by
  refine posted_le_of_bands (price := amount Y E) ?_
  intro j
  by_cases h : j.val < 3
  · refine (Cohorts.directPrice choose h (Y j) (plain j h)).trans (le_of_eq ?_)
    rw [amount, if_pos h, mul_div_cancel_right₀ _ (by norm_num)]
  · have hj : 3 ≤ j.val := not_lt.mp h
    rw [amount, if_neg h, mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ hj _ (splitLoss due j)

#print axioms posted_le_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

import Uniform2754ChainRadiusProofJointShiftDeck
import Uniform2754ChainBandsPosted
import Uniform2752LocalFourRetained
import Uniform2752LocalFourJoint

/-! Statement and proofs; built by the lead before landing.

LocalFour, the composed bound. `posted_le_adjusted_four` is `posted_le_adjusted` for `localFour`
(`collectBill`, `directPriceFour` on the direct bands, `localFour_bill_le` and `lossBill` on the loss
bands). `four_at_natural_four` is `four_at_natural` for `localFour` at the shared joint table and the
natural deck, with no `Current`: the direct bands by `fourCheck_joint`, then `combinedPrice`.
`four_total_at_four` takes the direct and terminal bounds `D`, `T` as hypotheses, and
`actualFour_total` gives `tableCost actualFour ≤ (D + T + 123/1000)/10^6` through `localFour26`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex.Wide Reentry.Partial.Flex.Wide.History2754 Reentry.Partial.Flex.Wide.History2754.Witness
open Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)

namespace Bulk

theorem posted_le_adjusted_four {choose : Guide} {Y : Band → Cohorts.Offset.Tables} {E : LossDeck}
    (plain : FourDirect choose Y) (due : Due choose E) :
    tableCost (posted (localFour choose) 26) ≤ (∑ j, amount Y E j)/10^6 := by
  refine (collectBill _ _).trans ?_
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j.val < 3
  · refine (Cohorts.Offset.directPriceFour choose h (Y j) (plain j h)).trans (le_of_eq ?_)
    rw [amount, if_pos h, mul_div_cancel_right₀ _ (by norm_num)]
  · have hj : 3 ≤ j.val := not_lt.mp h
    rw [amount, if_neg h, mul_div_cancel_right₀ _ (by norm_num)]
    exact (localFour_bill_le choose 26 j).trans (lossBill _ hj _ (splitLoss due j))

theorem four_at_natural_four {unit : ℕ} (hu : 0 < unit) :
    tableCost (posted (localFour guide) 26) ≤
      (directPrice unit (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)
        + dutyPrice (Radius.naturalDeck gridUnit))/10^6 := by
  have plain : FourDirect guide
      (fun _ => fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) :=
    fun j hj i n lo hi d => PhysicalSum.ChainRim.Temperature.fourCheck_joint sharedRaw.expand
      sharedReady j hj i n lo hi d
  have post := posted_le_adjusted_four plain (Radius.naturalChecked (R := gridUnit) (by decide))
  have comb := combinedPrice hu
    (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)
    (Radius.naturalDeck gridUnit)
  unfold retainedPrice at comb
  refine post.trans ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mpr ?_)
  linarith only [comb]

theorem four_total_at_four {unit : ℕ} (hu : 0 < unit) {D T : ℚ}
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
    tableCost (posted (localFour guide) 26) ≤ (D + T)/10^6 :=
  (four_at_natural_four hu).trans
    ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mpr (by linarith only [direct, terminal]))

theorem actualFour_total {unit : ℕ} (hu : 0 < unit) {D T : ℚ}
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
    tableCost actualFour ≤ (D + T + 123/1000)/10^6 :=
  localFour26 guide (four_total_at_four hu direct terminal)

#print axioms posted_le_adjusted_four
#print axioms four_at_natural_four
#print axioms actualFour_total
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight

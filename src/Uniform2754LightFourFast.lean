import JoinedAgeLinear
/-!
UNTESTED (not built by the author).

Row form of the four-menu final price: `fourFast` is the row sum of `rowWeight` times the sum over the four menus of
`WideFinal.contracted`.  This is the shape that a termwise (row by row) bound against the packed b7 digit consumes.
No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank

namespace Later

theorem fourFast_rows (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    fourFast R i q h j w =
      ∑ x ∈ range ((q+1)^2), rowWeight q (Event.width i) w x *
        ∑ d, WideFinal.contracted 5 R i q d h false w (x%(q+1)) (x/(q+1)) := by
  show (∑ d, fast 5 R i q d h false w) = _
  unfold fast
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

#print axioms fourFast_rows
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754LightFourFast
/-!
UNTESTED (not built by the author).

`fourFast_div`: the four-menu final price divided by the row unit is the sum over the valid rows `(E, L')` of
`z / 4096^(E+L') * (price / (8 * 23120^(k+E+L'+1) * R))`, where `z` is the unpacked incoming word digit of the row and
`price` the sum over the four menus of `WideFinal.contracted`.  This is exactly the per-row normalization of the packed
b7 digit (`band` times the normalized menu price), obtained from `rowScale`.  No `sorry`.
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

theorem fourFast_div (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    (fourFast R i q h j w : ℚ) / (rowUnit R q : ℚ) =
      ∑ x ∈ range ((q+1)^2),
        if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
              (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x : ℚ) /
              4096^((x%(q+1))+(x/(q+1))) *
            (((∑ d, WideFinal.contracted 5 R i q d h false w (x%(q+1)) (x/(q+1)) : ℕ) : ℚ) /
              ((8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R : ℕ) : ℚ))
        else 0 := by
  rw [fourFast_rows, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hc : w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q
  · rw [if_pos hc, rowScale R q w.k (x%(q+1)) (x/(q+1)) _ _ (by omega)]
    unfold rowWeight
    simp only [if_pos hc]
    try rfl
  · rw [if_neg hc]
    unfold rowWeight
    simp [hc]

#print axioms fourFast_div
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754LightWalkFees
import Uniform2754ChainRadiusProofJointShiftLightTotal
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later
/-- UNTESTED.  The root of a load is bounded by one step on the sixth stage ceiling (`walk_seven_le`). -/
theorem finalRoot_le_of_fees (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ)
    (Φ : ℕ → Paired.Duty.Numeric.Kernel)
    (h0 : ∀ a x, valid x q → (fun h _ w => fast 5 R i q d h false w) a true x ≤ Φ 0 a true x)
    (hs : ∀ m, m < 7 → ∀ j w, valid w q →
      ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) (7-(m+1)) q w j true
        (incomingWord (Event.width i) (7-(m+1)) q w) (Φ m) n ≤ Φ (m+1) j true w)
    (B : ℕ)
    (hroot : ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) 0 q (Paired.Duty.start (origin l)) false false
      (incomingWord (Event.width i) 0 q (Paired.Duty.start (origin l))) (Φ 6) n ≤ B) :
    finalRoot R i q d l ≤ B :=
  walk_seven_le 5 (Event.width i) q (fun h _ w => fast 5 R i q d h false w) Φ h0 hs false false _ B hroot

/-- UNTESTED.  The choose-weighted root sum of the terminal ticket is below the same sum of root bounds. -/
theorem rootSum_le (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (B : ℕ → ℕ)
    (hB : ∀ l, finalRoot R i q d l ≤ B l) :
    ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * finalRoot R i q d l) ≤
      ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * B l) :=
  sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hB l))

#print axioms finalRoot_le_of_fees
#print axioms rootSum_le
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

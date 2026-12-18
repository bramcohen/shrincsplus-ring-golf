import Uniform2754ChainRadiusProofJointShiftLightAll
import Uniform2754ChainRadiusProofJointShiftLightTable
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



def seedCap (h : Bool) (w : Window) := if h then 0 else taggedCap w.k

theorem seedLe (i : Fin 3) (d : Fin 4) (h : Bool) (w : Window) (hw : tagged 3 w) :
    ceilingThree i d h false w ≤ seedCap h w := by
  cases h
  · exact (restrictThree i d w).trans (allReady w hw)
  exact le_rfl

theorem threeDoor (i : Fin 3) (d : Fin 4) (T : Table)
    (h : ∀ a w, tagged 3 w → seedCap a w ≤ T 0 a true w)
    (s : ∀ m < 6, ∀ a w, tagged 3 w →
      tableStep 5 (Event.width i) 3 T m a w ≤ T (m+1) a true w) :
    TableOK 5 (Event.width i) 3 (fun a _ w => ceilingThree i d a false w) T :=
  ⟨fun a w hw => (seedLe i d a w hw).trans (h a w hw),s⟩

#print axioms threeDoor
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

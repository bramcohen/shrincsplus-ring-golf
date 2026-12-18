import Uniform2754ChainRadiusProofJointShiftLightWindow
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


set_option maxRecDepth 44000
set_option maxHeartbeats 7500000

theorem allSeven : ∀ k : Fin 2, ∀ x y z ty tz : Fin 4,
    k.val+x.val+y.val+z.val ≤ 3 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    restricted ⟨k,x,y,z,0,ty,tz⟩ ≤ taggedCap k := by decide +kernel

theorem allReady (w : Window) (hw : tagged 3 w) : restricted w ≤ taggedCap w.k := by
  by_cases h : w.k<2
  · unfold tagged valid at hw
    exact allSeven ⟨w.k,h⟩ ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩
      ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩ (by exact hw.1) hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  simp only [restricted,upperEntry,show ¬w.k+0%4+0/4≤1 by omega,
    show ¬w.k+1%4+1/4≤1 by omega,and_false,if_false,
    zero_add,Nat.zero_le]

#print axioms allReady
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

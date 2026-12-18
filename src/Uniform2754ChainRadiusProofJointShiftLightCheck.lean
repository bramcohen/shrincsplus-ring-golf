import Uniform2754ChainRadiusProofJointShiftLightCache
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


def countRun (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window) :=
  sumTo (lineCost u b q w h true (incomingWord u b q w) F) (q+1)

theorem runUpper (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hq : q≤5) (hw : valid w q) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ countRun u b q F h w := by
  unfold countRun
  rw [sumTo_eq]
  have hm := small q u b w (by omega) hu hw
  exact sum_le_sum fun n _ => lineCostLe _ _ _ _ _ _ _ _ _ hb hq hm

def CountChecked (u b q : ℕ) (F G : CountFee) :=
  ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val ≤ q →
    ∀ (ty tz : Fin (q+1)) (h : Bool), (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
      countRun u b q F h ⟨k,x,y,z,0,ty,tz⟩ ≤ G h k

theorem countCheckedLe (u b q : ℕ) (F G : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hl : 3≤q) (hq : q≤5) (hw : tagged q w)
    (ok : CountChecked u b q F G) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ G h w.k := by
  refine (runUpper _ _ _ _ _ _ hu hb hq hw.1).trans ?_
  unfold tagged valid at hw
  exact ok ⟨w.k,by omega⟩ ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ hw.1
    ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩ h hw.2.2.2.2.2.1 hw.2.2.2.2.2.2

#print axioms countCheckedLe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754ChainRadiusProofJointShiftLightCheck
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


abbrev Counter := ℕ → CountFee
def convert (W : Counter) : Table := fun m => countState (W m)

theorem useCounter (i : Fin 3) (d : Fin 4) (W : Counter)
    (seed : ∀ h k, W 0 h k = if h then 0 else taggedCap k)
    (ok : ∀ m < 6, CountChecked (Event.width i) (6-m) 3 (W m) (W (m+1))) :
    TableOK 5 (Event.width i) 3 (fun a _ w => ceilingThree i d a false w) (convert W) := by
  apply threeDoor
  · intro h w _
    simp only [convert,countState,seedCap,seed]
    exact le_rfl
  intro m hm a w hw
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  unfold tableStep convert
  rw [show 7-(m+1)=6-m by omega]
  exact countCheckedLe _ _ _ _ _ _ _ hu (by omega) le_rfl (by decide) hw (ok m hm)

def countStage (u q : ℕ) (b : Fin 11) (V : Marked → ℕ) (W : Counter) :=
  ∑ y ∈ (allMarked q).image young,
    sumTo (lineCost u b q (Paired.Duty.start y) false false (incoming q u b 14 y (V y))
      (W (7-(b.val+1)))) (q+1)

def countRoot (u q l : ℕ) (W : Counter) :=
  let w := Paired.Duty.start (origin l)
  sumTo (lineCost u 0 q w false false (incomingWord u 0 q w) (W 6)) (q+1)

theorem countRootLe (i : Fin 3) (l : ℕ) (W : Counter) (hl : l<4) :
    viaRoot (convert W) i 3 l ≤ countRoot (Event.width i) 3 l W := by
  unfold viaRoot countRoot
  dsimp only
  rw [sumTo_eq]
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  have hw : valid (Paired.Duty.start (origin l)) 3 := by
    simp [valid,Paired.Duty.start,origin]
    omega
  exact sum_le_sum fun n _ => lineCostLe _ _ _ _ _ _ _ _ _ (by decide) (by decide)
    (small _ _ _ _ (by decide) hu hw)

theorem countStageLe (i : Fin 3) (b : Fin 11) (hb : b.val ≤ 7) (W : Counter) (V : Marked → ℕ) :
    viaTable (convert W) i 3 b V ≤ countStage (Event.width i) 3 b V W := by
  unfold viaTable countStage
  dsimp only
  simp only [sumTo_eq]
  exact sum_le_sum fun y hy => sum_le_sum fun n _ =>
    lineCostLe _ _ _ _ _ _ _ _ _ hb (by decide) (incomingSmall _ _ _ _ _ (by decide) hy)

#print axioms countStageLe
#print axioms countRootLe
#print axioms useCounter
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

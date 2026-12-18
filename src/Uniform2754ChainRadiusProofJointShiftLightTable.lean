import Uniform2754ChainRadiusProofJointShiftLightSums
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



theorem youngTagged (q : ℕ) (y : Marked) (hy : y ∈ (allMarked q).image young) :
    tagged q (Paired.Duty.start y) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have hw := (memUniverse s q).mp hs
  simp [tagged,valid,young,Paired.Duty.start,Sound,Counts.size] at hw ⊢
  omega

def viaTable (T : Table) (i : Fin 3) (q : ℕ) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false
      (incoming q u b.val 14 y (V y)) (T (7-(b.val+1))) n

theorem viaTableLe {cap : Charge} {i : Fin 3} {q : ℕ} {d : Fin 4} {T : Table}
    (ok : TableOK 5 (Event.width i) q (fun h _ w => cap i d h false w) T)
    (b : Fin 11) (V : Marked → ℕ) :
    pricedStage cap i q d b V ≤ viaTable T i q b V := by
  unfold pricedStage viaTable
  dsimp only
  exact sum_le_sum fun y hy => sum_le_sum fun _ _ =>
    nextTagged _ _ _ _ _ _ _ _ _ _ _ (youngTagged _ _ hy)
      (tableBound ok (7-(b.val+1)) (by omega))

def viaRoot (T : Table) (i : Fin 3) (q l : ℕ) :=
  let u := Event.width i
  let w := Paired.Duty.start (origin l)
  ∑ n ∈ range (q+1), vectorCost 5 u 0 q w false false (incomingWord u 0 q w) (T 6) n

theorem viaRootLe {cap : Charge} {i : Fin 3} {q : ℕ} {d : Fin 4} {T : Table}
    (ok : TableOK 5 (Event.width i) q (fun h _ w => cap i d h false w) T)
    (l : ℕ) (hl : l < q+1) :
    pricedRoot cap i q d l ≤ viaRoot T i q l := by
  have hw : tagged q (Paired.Duty.start (origin l)) := by
    simp [tagged,valid,Paired.Duty.start,origin]
    omega
  unfold pricedRoot viaRoot
  conv_lhs => rw [walk]
  exact sum_le_sum fun _ _ => nextTagged _ _ _ _ _ _ _ _ _ _ _ hw (tableBound ok 6 le_rfl)

#print axioms viaRootLe
#print axioms viaTableLe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754ChainRadiusProofJointShiftLightGross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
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

open WarmCore.Intake.Light.Stream (Saved)
open WarmCore.Intake.Light (Setup)
def warmSource (S : Setup) (j : ℕ) := asMarked (jointSource (S.state j) (S.old j))

def HasLight (S : Setup) (j : ℕ) :=
  Stored S.q (warmSource S j) (encodeYoung S.q (warmSource S j))

theorem fromSaved {S : Setup} {j : ℕ} {W : Population} {D : ℕ → ℕ} {L : List ℕ}
    (r : Saved S j W D)
    (hf : (List.range (S.q+1)).map
      (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible W) S.q) = L)
    (h : ∀ k : Fin (S.q+1), L[k.val]! + D k.val < 2^192) :
    HasLight S j := by
  unfold HasLight warmSource
  rw [←r.seen,←r.costs]
  exact columnStored _ _ (grossAll _ _ _ _ hf h)

theorem fs {S : Setup} {j : ℕ} {W : Population} {D : ℕ → ℕ} {L : List ℕ}
    (r : Saved S j W D)
    (hf : (List.range (S.q+1)).map
      (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible W) S.q) = L)
    (h : ∀ k : Fin (S.q+1), L[k.val]! + D k.val < 2^192 := by decide +kernel) :
    HasLight S j := fromSaved r hf h

theorem fromSmall {S : Setup} {j : ℕ} {W : Population} {D : ℕ → ℕ}
    (r : Saved S j W D)
    (h : ∀ k : Fin (S.q+1), fitsColumn S.q (jointSource W D) k.val = true) :
    HasLight S j := by
  unfold HasLight warmSource
  rw [←r.seen,←r.costs]
  exact columnStored _ _ (fun k hk => h ⟨k,by omega⟩)

theorem prepared {D : Books} {q e t : ℕ} (i : Fin 3) (j h : ℕ)
    (r : HasLight (binding D (Event.width i) q e t) j)
    (hg : Guard (Event.width i) (j+1) h) (hq : q ≤ 28) (hj : j < 6)
    (C R : ℕ) (d : Fin 4) :
    let v := prescribed D (Event.width i) q e t j
    lightStage C R h i q d ⟨j+1,by omega⟩ (encodeYoung q v) =
      groupedStage C R i q d ⟨j+1,by omega⟩ v := by
  exact lightStageEq C R h i q d ⟨j+1, by omega⟩ _ _ hq hg r

end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

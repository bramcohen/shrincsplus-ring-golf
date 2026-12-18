import Uniform2754ChainRadiusProofJointShiftLightFivePaid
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




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
def endCell (k : ℕ) (off : Bool) :=
  ∀ x y z : Fin 6, ∀ ty tz : Fin 4,
    k+x.val+y.val+z.val ≤ 5 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    fewPrice off ⟨k,x,y,z,0,ty,tz⟩ ≤ fiveSeed off k

theorem closed00 : endCell 0 false := by unfold endCell;decide +kernel
theorem closed01 : endCell 0 true := by unfold endCell;decide +kernel
theorem closed10 : endCell 1 false := by unfold endCell;decide +kernel
theorem closed11 : endCell 1 true := by unfold endCell;decide +kernel
theorem closed20 : endCell 2 false := by unfold endCell;decide +kernel
theorem closed21 : endCell 2 true := by unfold endCell;decide +kernel

theorem closed30 : endCell 3 false := by unfold endCell;decide +kernel
theorem closed31 : endCell 3 true := by unfold endCell;decide +kernel

theorem fiveEntry : ReadyEnd 5 liveLimit pendingLimit fiveSeed := by
  intro off w hw
  by_cases h : w.k<4
  · have eq : endCell w.k off := by
      generalize w.k=k at h ⊢
      interval_cases k <;> cases off
      · exact closed00
      · exact closed01
      · exact closed10
      · exact closed11
      · exact closed20
      · exact closed21
      · exact closed30
      · exact closed31
    unfold tagged valid at hw
    refine (fewLe off w).trans ?_
    exact eq ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩
      hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=0) (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
  unfold collectRow
  dsimp only
  rw [if_neg (by omega)]

#print axioms fiveEntry
end FiveCandidate
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


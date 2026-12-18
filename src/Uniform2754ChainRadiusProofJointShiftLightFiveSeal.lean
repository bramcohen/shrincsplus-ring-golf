import Uniform2754ChainRadiusProofJointShiftLightFiveGroup
import Uniform2754ChainRadiusProofJointShiftLightFiveEntry
import Uniform2754ChainRadiusProofJointShiftLightFiveBillLive0
import Uniform2754ChainRadiusProofJointShiftLightFiveBillLive1
import Uniform2754ChainRadiusProofJointShiftLightFiveBillLive2
import Uniform2754ChainRadiusProofJointShiftLightFiveBillLive3
import Uniform2754ChainRadiusProofJointShiftLightFiveBillDue2
import Uniform2754ChainRadiusProofJointShiftLightFiveBillDue3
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

theorem fiveMenus (F : FrontFivePending) (G : RearFivePending) :
    SmallMenus 5 liveLimit pendingLimit := by
  refine ⟨by decide,by decide,fun d b m r h => frontFive r d b m h,?_,?_⟩
  · intro d w s m hm hs hx hw
    refine (menuPriceBound w (liveFlat5 d _ m hm) (frontFive 0 d _ m (by omega))
      s (by omega) (by omega) (by decide)).trans ?_
    have paid : passedLive w.k s := by
      generalize w.k=c at hs hw ⊢
      have hc : c≤3 := by omega
      interval_cases c <;> interval_cases s
      · exact billLive00
      · exact billLive10
      · exact billLive11
      · exact billLive20
      · exact billLive21
      · exact billLive22
      · exact billLive30
      · exact billLive31
      · exact billLive32
      · exact billLive33

    exact paid ⟨w.x,by omega⟩
  intro d w s m hm hs hx hw hl
  refine (menuPriceBound w (dueFlat5 d _ m hm (by omega) F G) (frontFive 1 d _ m (by omega))
    s hs (by omega) (by decide)).trans ?_
  have paid : passedDue w.k s := by
    generalize w.k=c at hs hw hl ⊢
    have hc : c≤3 := by omega
    have hu : s≤c-1 := by omega
    interval_cases c <;> interval_cases s
    · exact billDue20
    · exact billDue21
    · exact billDue30
    · exact billDue31
    · exact billDue32

  exact paid ⟨w.x,by omega⟩
#print axioms fiveMenus
end FiveCandidate
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


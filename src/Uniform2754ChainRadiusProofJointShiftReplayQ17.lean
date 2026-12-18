import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainWarmProofTraceFrameQ17
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
noncomputable section

def settings17 : Thresholds :=
  fun i _ => ![(1,4400205352908925007059617),(1,6049611941341120408428180),(1,187294221244038542761253051)] i

theorem accepts17 : Check grid settings17 16 := by
  intro _ i
  fin_cases i
  · exact Stream16Q17.allStages
  · exact Stream32Q17.allStages
  exact Stream64Q17.allStages

theorem reuse17 : measured 16 ≤ loadReplay grid settings17 16 :=
  loadUpper grid validated _ _ accepts17
#print axioms reuse17
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

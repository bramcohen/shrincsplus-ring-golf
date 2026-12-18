import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainWarmProofTraceFrameQ8
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
noncomputable section

def settings8 : Thresholds :=
  fun i _ => ![(1,495669369630916771287469),(1,1615684199649570727743729),(1,54588455008855657453175985)] i

theorem accepts8 : Check grid settings8 7 := by
  intro _ i
  fin_cases i
  · exact Stream16Q8.allStages
  · exact Stream32Q8.allStages
  exact Stream64Q8.allStages

theorem reuse8 : measured 7 ≤ loadReplay grid settings8 7 :=
  loadUpper grid validated _ _ accepts8
#print axioms reuse8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

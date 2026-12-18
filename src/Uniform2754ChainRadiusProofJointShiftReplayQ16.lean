import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainWarmProofTraceFrameQ16
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
noncomputable section

def settings16 : Thresholds :=
  fun i _ => ![(1,2586557984927882803661983),(1,3914122112914903339345742),(1,122362323676743858473291740)] i

theorem accepts16 : Check grid settings16 15 := by
  intro _ i
  fin_cases i
  · exact Stream16Q16.allStages
  · exact Stream32Q16.allStages
  exact Stream64Q16.allStages

theorem reuse16 : measured 15 ≤ loadReplay grid settings16 15 :=
  loadUpper grid validated _ _ accepts16
#print axioms reuse16
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

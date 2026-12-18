import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainWarmProofTraceFrameQ19
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
noncomputable section

def settings19 : Thresholds :=
  fun i _ => ![(1,15069632479549591020380023),(1,17101809867907415414443072),(1719,519285224570545157224967746)] i

theorem accepts19 : Check grid settings19 18 := by
  intro _ i
  fin_cases i
  · exact Stream16Q19.allStages
  · exact Stream32Q19.allStages
  exact Stream64Q19.allStages

theorem reuse19 : measured 18 ≤ loadReplay grid settings19 18 :=
  loadUpper grid validated _ _ accepts19
#print axioms reuse19
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
theorem row16Q19A0 : HasLight Stream16Q19.s 0 :=
  fromSaved Stream16Q19.h0 Stream16Q19.fineAt0 (by decide +kernel)
theorem row16Q19A1 : HasLight Stream16Q19.s 1 :=
  fromSaved Stream16Q19.h1 Stream16Q19.fineAt1 (by decide +kernel)
theorem row16Q19A2 : HasLight Stream16Q19.s 2 :=
  fromSaved Stream16Q19.h2 Stream16Q19.fineAt2 (by decide +kernel)
theorem row16Q19A3 : HasLight Stream16Q19.s 3 :=
  fromSaved Stream16Q19.h3 Stream16Q19.fineAt3 (by decide +kernel)
theorem row16Q19A4 : HasLight Stream16Q19.s 4 :=
  fromSaved Stream16Q19.h4 Stream16Q19.fineAt4 (by decide +kernel)
theorem row16Q19A5 : HasLight Stream16Q19.s 5 :=
  fromSaved Stream16Q19.h5 Stream16Q19.fineAt5 (by decide +kernel)
theorem row32Q19A0 : HasLight Stream32Q19.s 0 :=
  fromSaved Stream32Q19.h0 Stream32Q19.fineAt0 (by decide +kernel)
theorem row32Q19A1 : HasLight Stream32Q19.s 1 :=
  fromSaved Stream32Q19.h1 Stream32Q19.fineAt1 (by decide +kernel)
theorem row32Q19A2 : HasLight Stream32Q19.s 2 :=
  fromSaved Stream32Q19.h2 Stream32Q19.fineAt2 (by decide +kernel)
theorem row32Q19A3 : HasLight Stream32Q19.s 3 :=
  fromSaved Stream32Q19.h3 Stream32Q19.fineAt3 (by decide +kernel)
theorem row32Q19A4 : HasLight Stream32Q19.s 4 :=
  fromSaved Stream32Q19.h4 Stream32Q19.fineAt4 (by decide +kernel)
theorem row32Q19A5 : HasLight Stream32Q19.s 5 :=
  fromSaved Stream32Q19.h5 Stream32Q19.fineAt5 (by decide +kernel)
theorem row64Q19A0 : HasLight Stream64Q19.s 0 :=
  fromSaved Stream64Q19.h0 Stream64Q19.fineAt0 (by decide +kernel)
theorem row64Q19A1 : HasLight Stream64Q19.s 1 :=
  fromSaved Stream64Q19.h1 Stream64Q19.fineAt1 (by decide +kernel)
theorem row64Q19A2 : HasLight Stream64Q19.s 2 :=
  fromSaved Stream64Q19.h2 Stream64Q19.fineAt2 (by decide +kernel)
theorem row64Q19A3 : HasLight Stream64Q19.s 3 :=
  fromSaved Stream64Q19.h3 Stream64Q19.fineAt3 (by decide +kernel)
theorem row64Q19A4 : HasLight Stream64Q19.s 4 :=
  fromSaved Stream64Q19.h4 Stream64Q19.fineAt4 (by decide +kernel)
theorem row64Q19A5 : HasLight Stream64Q19.s 5 :=
  fromSaved Stream64Q19.h5 Stream64Q19.fineAt5 (by decide +kernel)
#print axioms row64Q19A5
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
theorem source19 : ready grid settings19 18 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact row16Q19A0
  · exact row16Q19A1
  · exact row16Q19A2
  · exact row16Q19A3
  · exact row16Q19A4
  · exact row16Q19A5
  · exact row32Q19A0
  · exact row32Q19A1
  · exact row32Q19A2
  · exact row32Q19A3
  · exact row32Q19A4
  · exact row32Q19A5
  · exact row64Q19A0
  · exact row64Q19A1
  · exact row64Q19A2
  · exact row64Q19A3
  · exact row64Q19A4
  · exact row64Q19A5
theorem flight19 : measured 18 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings19 18 p :=
  flightUpper grid validated _ _ accepts19 source19
#print axioms flight19
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse


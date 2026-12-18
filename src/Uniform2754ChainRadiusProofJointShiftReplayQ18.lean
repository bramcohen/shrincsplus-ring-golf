import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainWarmProofTraceFrameQ18
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
noncomputable section

def settings18 : Thresholds :=
  fun i _ => ![(1,7925875661574088883918455),(1,9900206370836513681627255),(16,303546076560533031818327804)] i

theorem accepts18 : Check grid settings18 17 := by
  intro _ i
  fin_cases i
  · exact Stream16Q18.allStages
  · exact Stream32Q18.allStages
  exact Stream64Q18.allStages

theorem reuse18 : measured 17 ≤ loadReplay grid settings18 17 :=
  loadUpper grid validated _ _ accepts18
#print axioms reuse18
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open WarmCore.Intake.Light.Stream
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
theorem row16Q18A0 : HasLight Stream16Q18.s 0 :=
  fromSaved Stream16Q18.h0 Stream16Q18.fineAt0 (by decide +kernel)
theorem row16Q18A1 : HasLight Stream16Q18.s 1 :=
  fromSaved Stream16Q18.h1 Stream16Q18.fineAt1 (by decide +kernel)
theorem row16Q18A2 : HasLight Stream16Q18.s 2 :=
  fromSaved Stream16Q18.h2 Stream16Q18.fineAt2 (by decide +kernel)
theorem row16Q18A3 : HasLight Stream16Q18.s 3 :=
  fromSaved Stream16Q18.h3 Stream16Q18.fineAt3 (by decide +kernel)
theorem row16Q18A4 : HasLight Stream16Q18.s 4 :=
  fromSaved Stream16Q18.h4 Stream16Q18.fineAt4 (by decide +kernel)
theorem row16Q18A5 : HasLight Stream16Q18.s 5 :=
  fromSaved Stream16Q18.h5 Stream16Q18.fineAt5 (by decide +kernel)
theorem row32Q18A0 : HasLight Stream32Q18.s 0 :=
  fromSaved Stream32Q18.h0 Stream32Q18.fineAt0 (by decide +kernel)
theorem row32Q18A1 : HasLight Stream32Q18.s 1 :=
  fromSaved Stream32Q18.h1 Stream32Q18.fineAt1 (by decide +kernel)
theorem row32Q18A2 : HasLight Stream32Q18.s 2 :=
  fromSaved Stream32Q18.h2 Stream32Q18.fineAt2 (by decide +kernel)
theorem row32Q18A3 : HasLight Stream32Q18.s 3 :=
  fromSaved Stream32Q18.h3 Stream32Q18.fineAt3 (by decide +kernel)
theorem row32Q18A4 : HasLight Stream32Q18.s 4 :=
  fromSaved Stream32Q18.h4 Stream32Q18.fineAt4 (by decide +kernel)
theorem row32Q18A5 : HasLight Stream32Q18.s 5 :=
  fromSaved Stream32Q18.h5 Stream32Q18.fineAt5 (by decide +kernel)
theorem row64Q18A0 : HasLight Stream64Q18.s 0 :=
  fromSaved Stream64Q18.h0 Stream64Q18.fineAt0 (by decide +kernel)
theorem row64Q18A1 : HasLight Stream64Q18.s 1 :=
  fromSaved Stream64Q18.h1 Stream64Q18.fineAt1 (by decide +kernel)
theorem row64Q18A2 : HasLight Stream64Q18.s 2 :=
  fromSaved Stream64Q18.h2 Stream64Q18.fineAt2 (by decide +kernel)
theorem row64Q18A3 : HasLight Stream64Q18.s 3 :=
  fromSaved Stream64Q18.h3 Stream64Q18.fineAt3 (by decide +kernel)
theorem row64Q18A4 : HasLight Stream64Q18.s 4 :=
  fromSaved Stream64Q18.h4 Stream64Q18.fineAt4 (by decide +kernel)
theorem row64Q18A5 : HasLight Stream64Q18.s 5 :=
  fromSaved Stream64Q18.h5 Stream64Q18.fineAt5 (by decide +kernel)
#print axioms row64Q18A5
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
theorem source18 : ready grid settings18 17 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact row16Q18A0
  · exact row16Q18A1
  · exact row16Q18A2
  · exact row16Q18A3
  · exact row16Q18A4
  · exact row16Q18A5
  · exact row32Q18A0
  · exact row32Q18A1
  · exact row32Q18A2
  · exact row32Q18A3
  · exact row32Q18A4
  · exact row32Q18A5
  · exact row64Q18A0
  · exact row64Q18A1
  · exact row64Q18A2
  · exact row64Q18A3
  · exact row64Q18A4
  · exact row64Q18A5
theorem flight18 : measured 17 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings18 17 p :=
  flightUpper grid validated _ _ accepts18 source18
#print axioms flight18
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse


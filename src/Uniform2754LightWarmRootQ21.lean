import Uniform2754LightWarmCuts
import Uniform2754LightTraceStrip
import Uniform2754LightRootClosed

/-! UNTESTED. Late root checks at load 21 for the three widths with the computed cut pair, one kernel theorem per width. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open WarmCore.Intake.Light (rootClosed rootClosed_test)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 35000 in
set_option exponentiation.threshold 65536 in
theorem warmRoot16Q21 : rootClosed (traceSetup 20 (warmCuts 20) 0) = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 35000 in
set_option exponentiation.threshold 65536 in
theorem warmRoot32Q21 : rootClosed (traceSetup 20 (warmCuts 20) 1) = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 35000 in
set_option exponentiation.threshold 65536 in
theorem warmRoot64Q21 : rootClosed (traceSetup 20 (warmCuts 20) 2) = true := by
  decide +kernel

#print axioms warmRoot16Q21
#print axioms warmRoot32Q21
#print axioms warmRoot64Q21
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

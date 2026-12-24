import Uniform2754LightWarmCuts
import Uniform2754LightTraceStrip
import Uniform2754LightRootClosed

/-! UNTESTED. First late root check at width 64, load 20, independent of later rank tables. -/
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
theorem warmRoot64Q20 : rootClosed (traceSetup 19 (warmCuts 19) 2) = true := by
  decide +kernel

theorem warmTest64Q20 : (traceSetup 19 (warmCuts 19) 2).test 0 = true :=
  rootClosed_test _ warmRoot64Q20

#print axioms warmTest64Q20
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

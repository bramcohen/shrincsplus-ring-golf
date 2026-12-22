import Uniform2754LightWarmRootQ21
import Uniform2754LightWarmRootQ22
import Uniform2754LightWarmRootQ23
import Uniform2754LightWarmRootQ24
import Uniform2754LightWarmRootQ25
import Uniform2754LightWarmRootQ26
import Uniform2754LightWarmRootQ27
import Uniform2754LightWarmRootQ28

/-! UNTESTED. The root guard for every width at loads 21 to 28: warmRoot_range covers t from 20 to 27 by cases on t and the width, each case being one of the independent per-load kernel theorems. No sorry. -/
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

theorem warmRoot_range (t : Fin 28) (h20 : 20 ≤ t.val) (i : Fin 3) :
    rootClosed (traceSetup t (warmCuts t) i) = true := by
  obtain ⟨v, hv⟩ := t
  simp only at h20
  interval_cases v
  · fin_cases i
    · exact warmRoot16Q21
    · exact warmRoot32Q21
    · exact warmRoot64Q21
  · fin_cases i
    · exact warmRoot16Q22
    · exact warmRoot32Q22
    · exact warmRoot64Q22
  · fin_cases i
    · exact warmRoot16Q23
    · exact warmRoot32Q23
    · exact warmRoot64Q23
  · fin_cases i
    · exact warmRoot16Q24
    · exact warmRoot32Q24
    · exact warmRoot64Q24
  · fin_cases i
    · exact warmRoot16Q25
    · exact warmRoot32Q25
    · exact warmRoot64Q25
  · fin_cases i
    · exact warmRoot16Q26
    · exact warmRoot32Q26
    · exact warmRoot64Q26
  · fin_cases i
    · exact warmRoot16Q27
    · exact warmRoot32Q27
    · exact warmRoot64Q27
  · fin_cases i
    · exact warmRoot16Q28
    · exact warmRoot32Q28
    · exact warmRoot64Q28

#print axioms warmRoot_range
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

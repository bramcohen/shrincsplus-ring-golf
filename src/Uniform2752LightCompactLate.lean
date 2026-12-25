import Uniform2752LightSmallLate16
import Uniform2752LightSmallLate32
import Uniform2752LightSmallLate64

/-! UNTESTED. The compact late setup of all three widths. -/
set_option autoImplicit false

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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

/-- UNTESTED. The compact late setup of width index `i`, dispatching `compactLate16`, `compactLate32` and `compactLate64`. -/
def compactLate (i : Fin 3) (q : ℕ) : WarmCore.Intake.Light.Setup :=
  match i with
  | 0 => compactLate16 q
  | 1 => compactLate32 q
  | 2 => compactLate64 q

/-- UNTESTED. Every test of the trace setup at a late load is the test of `compactLate`, by `fin_cases i`; the compact setup does not touch
the 29 layer grid data. -/
theorem warmTest_eq_compact (t : Fin 28) (h : 19 ≤ t.val) (i : Fin 3) (j : ℕ) :
    (traceSetup t (warmCuts t) i).test j = (compactLate i (t.val + 1)).test j := by
  fin_cases i
  · exact warmTest_eq_compact16 t h j
  · exact warmTest_eq_compact32 t h j
  · exact warmTest_eq_compact64 t h j

#print axioms warmTest_eq_compact
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightTraceStrip
import Uniform2754LightTraceTests
import Uniform2754LightJoinedSplit
import Uniform2754ChainRadiusProofJointShiftLightSmallUse3to5
import Uniform2754ChainRadiusProofJointShiftLightSmallUse6to7

/-! UNTESTED. Trace rows for the small loads `t = 2 .. 6` (`q = 3 .. 7`), where no stream exists. The existing
`accepts3 .. accepts7` give `Check grid (settingsAt t) t`; its six stage tests turn into `TraceRows.ofTests`.
`smallRows t lo hi i : TraceRows (traceSetup t (settingsAt t) i)`. No `sorry`. -/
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
open _root_.Uniform2754.LightNumericBill (TraceRows)

theorem accepts_small (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 6) :
    Check grid (settingsAt t) t := by
  obtain ⟨v, hv⟩ := t
  simp only at lo hi
  interval_cases v
  exacts [accepts3, accepts4, accepts5, accepts6, accepts7]

theorem small_test (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 6) (i : Fin 3) :
    ∀ j, j < 6 → (traceSetup t (settingsAt t) i).test j = true :=
  fun j hj => List.all_eq_true.mp (accepts_small t lo hi (by omega) i) j (List.mem_range.mpr hj)

def smallRows (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 6) (i : Fin 3) :
    TraceRows (traceSetup t (settingsAt t) i) :=
  TraceRows.ofTests _ (small_test t lo hi i)

#print axioms small_test
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2752LightTraceStrip
import Uniform2754LightLateDotTest
import Uniform2754LightLateOccupancy

/-! UNTESTED. Late trace setup tests three to five from the dot cube on the selected occupancy. -/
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

/-- UNTESTED. Test `j` of the late trace setup, `3 <= j < 6`, from the dot cube on the selected occupancy `lateOccupancy`: the width bound by
`fin_cases i`, the load bound from `t.isLt`, then `lateDot_test` and `lateOccupancy_eq`. -/
theorem lateTest_of_dot (t : Fin 28) (cuts : Thresholds) (i : Fin 3) (j : ℕ) (h3 : 3 ≤ j) (h6 : j < 6)
    (hd : _root_.Uniform2754.LightNumericBill.dotCube (traceSetup t cuts i) j
      (_root_.Uniform2754.LightNumericBill.lateOccupancy (traceSetup t cuts i) j) = true) :
    (traceSetup t cuts i).test j = true := by
  have hu : (traceSetup t cuts i).u ≤ 64 := by
    show Event.width i ≤ 64
    fin_cases i <;> decide
  have hq : (traceSetup t cuts i).q ≤ 28 := by
    have := t.isLt
    show t.val + 1 ≤ 28
    omega
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [_root_.Uniform2754.LightNumericBill.lateOccupancy_eq _ _ h3 (by omega)] at hd
  exact _root_.Uniform2754.LightNumericBill.lateDot_test _ hu hq n (by omega) hd

#print axioms lateTest_of_dot
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightTraceSweep
import Uniform2754LightLateOfFlight

/-! UNTESTED. The flight check and the late rows from one shared sweep per width. `check_of_sweeps` gives
`Reuse.Check grid cuts t` from `sweepAux (traceSetup t cuts i) 6 0 state0 = true` for the three widths, and
`lateOfSweeps` gives `LateRows data` from the same sweeps for every load `t >= 19`, so the six guard tests of
each width are evaluated with each state computed once. No `sorry`. -/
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

open _root_.Uniform2754.LightNumericBill (TraceRows sweepAux tests_of_sweep)

theorem check_of_sweeps (t : Fin 28) (cuts : Thresholds)
    (h : ∀ i, sweepAux (traceSetup t cuts i) 6 0 ((traceSetup t cuts i).state 0) = true) :
    Reuse.Check grid cuts t :=
  fun _ i => List.all_eq_true.mpr fun j hj => tests_of_sweep _ (h i) j (List.mem_range.mp hj)

def lateOfSweeps {data : Fin 28 → TileData}
    (h : ∀ t : Fin 28, 19 ≤ t.val → ∀ i,
      sweepAux (traceSetup t (data t).cuts i) 6 0 ((traceSetup t (data t).cuts i).state 0) = true) :
    LateRows data :=
  fun t ht i => _root_.Uniform2754.LightNumericBill.TraceRows.ofSweep _ (h t ht i)

#print axioms check_of_sweeps
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

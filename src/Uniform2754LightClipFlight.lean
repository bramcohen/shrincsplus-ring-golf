import Uniform2754LightSweepCheck
import Uniform2754LightClipSweep
import Uniform2754LightRootClosed

/-! UNTESTED. Reduced six-stage flight for a single late load. -/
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


open _root_.Uniform2754.LightNumericBill (squareTail sweep_of_root_tail sweepAux)
open WarmCore.Intake.Light (Setup rootClosed rootClosed_test)

def reducedFlight (s : Setup) : Bool :=
  rootClosed s && squareTail s 5 0 (s.state 1)

theorem reducedFlight_sweep (s : Setup) (h : reducedFlight s = true) :
    sweepAux s 6 0 (s.state 0) = true := by
  unfold reducedFlight at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hr, ht⟩ := h
  exact sweep_of_root_tail s (rootClosed_test s hr) ht

theorem check_of_reduced (t : Fin 28) (cuts : Thresholds)
    (h : ∀ i, reducedFlight (traceSetup t cuts i) = true) : Reuse.Check grid cuts t :=
  check_of_sweeps t cuts fun i => reducedFlight_sweep _ (h i)

#print axioms check_of_reduced
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightTailInvoice
import Uniform2754LightFillAmount
import Uniform2754LightMarkedInvoice

/-! UNTESTED. The final sum uses the raw partial tables. Missing
labels are never read during reduction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem total_le_limited (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals)
    (ok : ∀ i, F.LimitedInvoice t tags slots extra hits T i)
    (weights : ∀ i b, 1 ≤ b → b ≤ 6 →
      FitMenu.MarkedWeights (Event.width i) b (t.val+1)
        ((F.markedInputs t tags slots extra b).menus i (6-b)) (W i b)) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have units (b : ℕ) (i : Fin 3) :
      F.markedUnits t tags slots extra hits (fillTail t T) W b i =
        F.markedUnits t tags slots extra hits T W b i := by
    by_cases h : b ≤ 2
    · simp only [markedUnits, pairedUnit, fillTail, if_pos h, FitMenu.pairedAmount_fill]
    · simp only [markedUnits, fillTail, if_neg h]
  have bound := F.total_le_marked t tags slots extra hits (fillTail t T) W
    (fun i => (ok i).complete) weights
  simpa only [units] using bound

#print axioms total_le_limited
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

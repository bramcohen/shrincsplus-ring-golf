import Uniform2752LightFoldedStep
import Uniform2752LightFoldedCached

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightStepInitial` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The stage-chained checks `StepOK` feed the cached initial payload: with `StepOK (neutralMenu p) cache`
(stage 0 digits against the first row, each later row against one chain stage from the previous cached menu) the cached tags,
the cached hits and `cachedInitial p cache` equal the chained `foldedTags`, `foldedHits` and `initialPayload p`. With all
widths zero nothing is checked (`stepInitial_absent`). No `sorry`. -/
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
namespace FittedLoad

theorem cachedHits_of_step (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : StepOK p cache) : cachedHits p cache = foldedHits p := by
  funext i
  unfold cachedHits foldedHits
  rw [cachedTags_of_step p cache ok]

end FittedLoad

namespace BankLoad

theorem cachedInitial_of_step (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : FittedLoad.StepOK (FittedLoad.neutralMenu p) cache) :
    cachedInitial p cache = initialPayload p := by
  unfold cachedInitial initialPayload
  dsimp only
  rw [FittedLoad.cachedHits_of_step _ cache ok, FittedLoad.cachedTags_of_step _ cache ok]

theorem stepInitial_absent (p : Fin 3 → ℕ → Menu) :
    cachedInitial p (fun _ _ => (0, 0)) = initialPayload p :=
  cachedInitial_absent p

#print axioms cachedInitial_of_step
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

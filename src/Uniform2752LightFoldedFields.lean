import Uniform2752LightFoldedResume

/-! UNTESTED. Use the neutral terminal base by construction. The remaining bases determine every tag and hit price used by the load-three bill. -/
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


def neutralMenu (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) : Menu :=
  if m = 0 then fun _ _ => S else p i m

def foldedHits (p : Fin 3 → ℕ → Menu) (i : Fin 3) :=
  FitMenu.leastHits (Event.width i) 3 ((three p).base i 6) (threeStored p (foldedTags p) i 5)

theorem folded_fields (p : Fin 3 → ℕ → Menu) :
    StoredChecks (neutralMenu p) (foldedTags (neutralMenu p)) (foldedHits (neutralMenu p)) := by
  let base := neutralMenu p
  have first : ∀ i g, ∀ j < 4, base i 0 g j = S := fun _ _ _ _ => rfl
  let D := threeComputedData base first
  have tags : foldedTags base = D.tagFields := foldedTags_eq base first
  have hits : foldedHits base = D.rootFields := by
    funext i
    rw [foldedHits, tags, D.stored_eq i 5 (by decide)] <;> rfl
  change StoredChecks base (foldedTags base) (foldedHits base)
  rw [tags, hits]
  exact D.stored_checks first

#print axioms folded_fields
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightFoldedCache

/-! UNTESTED. `folded_fields` for the cached load-three rows: `StoredChecks` of the neutral menus with `cachedTags` and
`cachedHits` in place of `foldedTags` and `foldedHits`, given the digit checks of the retained rows. With every width zero
(`folded_cached_absent`) it needs no check and is `folded_fields` itself. No `sorry`. -/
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

theorem folded_cached (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : ∀ i m, 0 < (cache i m).1 → ∀ n, n < 384 →
      _root_.Uniform2754.LightLiveFit.unpackFast (cache i m).1 (cache i m).2 n =
        foldedRow (neutralMenu p) i m n) :
    StoredChecks (neutralMenu p) (cachedTags (neutralMenu p) cache) (cachedHits (neutralMenu p) cache) := by
  rw [cachedTags_eq (neutralMenu p) cache ok, cachedHits_eq (neutralMenu p) cache ok]
  exact folded_fields p

theorem folded_cached_absent (p : Fin 3 → ℕ → Menu) :
    StoredChecks (neutralMenu p) (cachedTags (neutralMenu p) (fun _ _ => (0, 0)))
      (cachedHits (neutralMenu p) (fun _ _ => (0, 0))) :=
  folded_cached p _ (fun _ _ h => absurd h (Nat.lt_irrefl 0))

#print axioms folded_cached
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

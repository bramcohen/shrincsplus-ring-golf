import Uniform2752LightFoldedFields
import Uniform2754LightOptRow

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFoldedCache` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Load three: cache the five stage tag rows before the hits are computed. `foldedRow p i m n` is the tag of
stage `m` at slot `n = 64 * g + j` (columns `j < 64` of `foldedTags`, which already skips the four base columns); `cachedTags p cache` reads each retained row `(width, packed)` through `optRow`
(shift and mask, zero width absent) and computes the rest; `cachedTags_eq` shows it equals `foldedTags p` once the retained
digits are checked, and `cachedHits` is `foldedHits` built from the cached tags, equal by `cachedHits_eq`, so the chain
that reconstructs every earlier stage is skipped for cached rows. No `sorry`. -/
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

variable (p : Fin 3 → ℕ → Menu)

/-- The tag row of stage `m` as a function of its 384 tag slots `n = 64 * g + t`. -/
def foldedRow (i : Fin 3) (m n : ℕ) : ℕ := foldedTags p i m (n/64) (n%64)

/-- The load-three tag menus with each retained row read through `optRow` (shift and mask), the other entries computed. -/
def cachedTags (cache : Fin 3 → ℕ → ℕ × ℕ) (i : Fin 3) (m : ℕ) : Menu := fun g j =>
  if g < 6 ∧ j < 64 then
    _root_.Uniform2754.LightLiveFit.optRow (cache i m).1 (cache i m).2 384 (foldedRow p i m) (64*g + j)
  else foldedTags p i m g j

theorem cachedTags_eq (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : ∀ i m, 0 < (cache i m).1 → ∀ n, n < 384 →
      _root_.Uniform2754.LightLiveFit.unpackFast (cache i m).1 (cache i m).2 n = foldedRow p i m n) :
    cachedTags p cache = foldedTags p := by
  funext i m g j
  unfold cachedTags
  by_cases h : g < 6 ∧ j < 64
  · rw [if_pos h, _root_.Uniform2754.LightLiveFit.optRow_eq _ _ _ _ (ok i m)]
    simp only [foldedRow]
    rw [show (64*g + j)/64 = g by omega, show (64*g + j)%64 = j by omega]
  · rw [if_neg h]

/-- The load-three hits computed from the cached tag rows instead of the earlier-stage chain. -/
def cachedHits (cache : Fin 3 → ℕ → ℕ × ℕ) (i : Fin 3) :=
  FitMenu.leastHits (Event.width i) 3 ((three p).base i 6) (threeStored p (cachedTags p cache) i 5)

theorem cachedHits_eq (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : ∀ i m, 0 < (cache i m).1 → ∀ n, n < 384 →
      _root_.Uniform2754.LightLiveFit.unpackFast (cache i m).1 (cache i m).2 n = foldedRow p i m n) :
    cachedHits p cache = foldedHits p := by
  funext i
  unfold cachedHits foldedHits
  rw [cachedTags_eq p cache ok]

/-- With every row absent no check is needed. -/
theorem cachedTags_absent : cachedTags p (fun _ _ => (0, 0)) = foldedTags p :=
  cachedTags_eq p _ (fun _ _ h => absurd h (Nat.lt_irrefl 0))

#print axioms cachedTags_eq
#print axioms cachedHits_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightShortField
import Uniform2754LightTagBlocks

/-! UNTESTED. Split the tag table at arbitrary boundaries and evaluate
each block on group-specific count ranges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def checkFitBlock (tags : ℕ → ℕ) (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (start len : ℕ) : Bool :=
  checkTags tags (shortField (need q D p f) q) start len

theorem checkFitBlock_iff (tags : ℕ → ℕ) (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (start len : ℕ) (inside : start + len ≤ 384) :
    checkFitBlock tags q D p f start len = true ↔
      checkTags tags (fit q D p f) start len = true := by
  rw [checkFitBlock, checkTags_iff, checkTags_iff]
  have same : ∀ n < start + len, shortField (need q D p f) q (n/64) (4+n%64) =
      fit q D p f (n/64) (4+n%64) := by
    intro n hn
    rw [shortField_eq _ q (n/64) (4+n%64) (by omega), fit, if_neg (by omega)]
  constructor
  · intro ok n lo hi
    exact (ok n lo hi).trans (same n hi)
  · intro ok n lo hi
    exact (ok n lo hi).trans (same n hi).symm

#print axioms checkFitBlock_iff
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

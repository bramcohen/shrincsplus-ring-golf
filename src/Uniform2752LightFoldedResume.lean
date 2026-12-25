import Uniform2752LightChainFields

/-! UNTESTED. The tag table has a numeric evaluator for each positive menu. Resume from the grouped first step using the folded recurrence. -/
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


namespace FitMenu

def foldedResume (u q : ℕ) (base : ℕ → Menu) (start : ℕ) (p : Menu) : ℕ → Menu
  | 0 => p
  | n+1 =>
    let b := 7-(start+n+1)
    let prev := foldedResume u q base start p n
    liveFit q (1000 * advanceUnit u b q 1) (base (start+n+1))
      (fun h w => 999 * foldedSparse u b q prev h true w)

theorem foldedResume_eq (u q : ℕ) (base : ℕ → Menu) (start : ℕ) (p : Menu) (m : ℕ) :
    foldedResume u q base start p m = resumeMenu u q base start p m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [foldedResume, resumeMenu, liveStep, ih, foldedSparse_eq, sparsePass_stage]

#print axioms foldedResume_eq
end FitMenu

namespace FittedLoad

def foldedTags (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) : Menu :=
  let base := (three p).base i
  let u := Event.width i
  let a := FitMenu.foldedResume u 3 base 1 (FitMenu.threeStep u (base 1)) m
  fun g j => a g (4+j)

theorem foldedTags_eq (p : Fin 3 → ℕ → Menu) (neutral : ∀ i g, ∀ j < 4, p i 0 g j = S) :
    foldedTags p = (threeComputedData p neutral).tagFields := by
  funext i m g j
  simp only [foldedTags, FitMenu.foldedResume_eq]
  change _ = threeComputed p i (m+1) g (4+j)
  rw [threeComputed, if_neg (Nat.succ_ne_zero m), FitMenu.threeMenus]

#print axioms foldedTags_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

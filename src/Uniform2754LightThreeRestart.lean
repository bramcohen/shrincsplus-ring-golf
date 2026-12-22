import Uniform2754LightThreeExactStep
import Uniform2754LightResumeMenu

/-! UNTESTED. Every menu after the terminal row starts with a two-group
transition. Only the terminal row itself uses the original definition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FitMenu

def threeMenus (u : ℕ) (base : ℕ → Menu) : ℕ → Menu
  | 0 => chain u 3 base Lthree 0
  | n+1 => resumeMenu u 3 base 1 (threeStep u (base 1)) n

theorem threeMenus_eq (u : ℕ) (base : ℕ → Menu)
    (neutral : ∀ g, ∀ j < 4, base 0 g j = S) :
    threeMenus u base = chain u 3 base Lthree := by
  funext m
  cases m with
  | zero => rfl
  | succ n =>
    rw [threeMenus]
    induction n with
    | zero => exact (threeStep_eq u base neutral).symm
    | succ n ih =>
      rw [resumeMenu, ih, liveStep, liveFit_eq, show 1+n=n+1 by omega]
      exact advanceMenu_eq u 3 (n+1) base Lthree

#print axioms threeMenus_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

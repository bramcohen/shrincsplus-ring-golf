import Uniform2754LightThreeExactStep
import Uniform2754LightLiveCache

/-! UNTESTED. No stored terminal tags are needed. The first cache
block is checked against the direct two-group transition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FitMenu

structure ThreeCache (u : ℕ) (base : ℕ → Menu) (tags : ℕ → ℕ → ℕ) (stop : ℕ) : Prop where
  first : checkTags (tags 1) (threeStep u (base 1)) 0 384 = true
  next : ∀ m, 1 ≤ m → m < stop → checkTags (tags (m+1))
    (liveStep u (7-(m+1)) 3 (base (m+1)) (cached base tags m)) 0 384 = true

theorem ThreeCache.exact {u : ℕ} {base : ℕ → Menu} {tags : ℕ → ℕ → ℕ} {stop : ℕ}
    (ok : ThreeCache u base tags stop) (neutral : ∀ g, ∀ j < 4, base 0 g j = S)
    (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ stop) : cached base tags m = chain u 3 base Lthree m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      rw [threeStep_eq u base neutral]
      have first := ok.first
      rw [threeStep, liveFit_eq] at first ⊢
      exact restore_eq _ _ _ _ (tags 1) (checkTags_all first)
    · have saved := ih (by omega) (by omega)
      have step := ok.next m (by omega) (by omega)
      rw [liveStep, liveFit_eq] at step
      rw [← advanceMenu_eq, ← saved, advanceMenu]
      exact restore_eq _ _ _ _ (tags (m+1)) (checkTags_all step)

#print axioms ThreeCache.exact
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

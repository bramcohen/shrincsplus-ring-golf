import Uniform2754LightTwoCaps
import Uniform2754LightRootStep
import Uniform2754LightRootCapCheck

/-! UNTESTED. The minimum preserves every field read from the true predecessor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem TwoTagUpper.root_le {p upper : Menu} (le : TwoTagUpper p upper)
    (u q : ℕ) (base : Menu) (hits : ℕ → ℕ)
    (checked : checkRootCaps u q base upper hits = true) :
    ticketRoot u q (advanceMenu u 1 q base p) ≤ ticketRoot u q (rootMenu base hits) := by
  let small : Menu := fun g j => min (p g j) (upper g j)
  have eq : SameTwoTags p small :=
    ⟨fun g hg j hj => (min_eq_left (le.base g hg j hj)).symm,
     fun g hg d hd => (min_eq_left (le.hits g hg d hd)).symm⟩
  rw [eq.root u q base]
  exact step_root_le_caps u q base small upper hits (fun _ _ => min_le_right _ _) checked

theorem root_le_two_caps (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (prev : Menu) (slots hits : ℕ → ℕ)
    (le : ∀ g j, chain u q base L 4 g j ≤ prev g j)
    (core : checkTwoCaps u q (base 5) prev slots = true)
    (last : checkRootCaps u q (base 6) (twoTagMenu (base 5) slots) hits = true) :
    ticketRoot u q (chain u q base L 6) ≤ ticketRoot u q (rootMenu (base 6) hits) := by
  have step := twoUpper_of_caps le core
  rw [show advanceMenu u 2 q (base 5) (chain u q base L 4) = chain u q base L 5 from
    advanceMenu_eq u q 4 base L] at step
  rw [← show advanceMenu u 1 q (base 6) (chain u q base L 5) = chain u q base L 6 from
    advanceMenu_eq u q 5 base L]
  exact step.root_le u q (base 6) hits last

#print axioms root_le_two_caps
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

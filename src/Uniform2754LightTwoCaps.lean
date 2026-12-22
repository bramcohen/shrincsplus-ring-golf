import Uniform2754LightTwoTagTable
import Uniform2754LightCapAdvance
import Uniform2754LightCapField

/-! UNTESTED. Row five reads just 16 fields per group for the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

structure TwoTagUpper (p r : Menu) : Prop where
  base : ∀ g < 6, ∀ j < 4, p g j ≤ r g j
  hits : ∀ g < 6, ∀ d < 16, p g (4+4*d) ≤ r g (4+4*d)

def checkTwoCaps (u q : ℕ) (base prev : Menu) (slots : ℕ → ℕ) :=
  (List.range 96).all fun n =>
    checkFieldCap q (1000 * advanceUnit u 2 q 1) base
      (fun h w => 999 * sparsePass u 2 q prev h true w) (n/16) (4*(n%16)) (slots n)

theorem twoUpper_of_caps {u q : ℕ} {base p prev : Menu} {slots : ℕ → ℕ}
    (le : ∀ g j, p g j ≤ prev g j)
    (ok : checkTwoCaps u q base prev slots = true) :
    TwoTagUpper (advanceMenu u 2 q base p) (twoTagMenu base slots) := by
  constructor
  · intro g _ j hj
    simp only [advanceMenu, fit, twoTagMenu, if_pos hj, le_refl]
  · intro g hg d hd
    simp only [checkTwoCaps, List.all_eq_true, List.mem_range] at ok
    have h := ok (16*g+d) (by omega)
    rw [show (16*g+d)/16=g by omega, show (16*g+d)%16=d by omega,
      checkFieldCap_iff _ _ _ _ g (4*d) _ hg (by omega)] at h
    simp only [sparsePass_stage] at h
    rw [twoTagMenu, if_neg (by omega), show (4+4*d-4)/4=d by omega]
    exact (advance_mono u 2 q base p prev le g (4+4*d)).trans h

#print axioms twoUpper_of_caps
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

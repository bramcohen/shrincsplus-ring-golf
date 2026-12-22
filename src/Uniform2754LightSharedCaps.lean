import Uniform2754LightTwoCaps
import Uniform2754LightSharedTags
import Uniform2754LightTicketUpper

/-! UNTESTED. Half the marked ticket fields are already certified for the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def checkExtraCaps (u q : ℕ) (base prev : Menu) (extra : ℕ → ℕ) :=
  (List.range 48).all fun n =>
    checkFieldCap q (1000 * advanceUnit u 2 q 1) base
      (fun h w => 999 * sparsePass u 2 q prev h true w)
      (n/8) (16*(n/2%4)+4*(n%2)+1) (extra n)

theorem shared_upper {u q : ℕ} {base p prev : Menu} {slots extra : ℕ → ℕ}
    (le : ∀ g j, p g j ≤ prev g j)
    (core : checkTwoCaps u q base prev slots = true)
    (more : checkExtraCaps u q base prev extra = true) :
    TicketUpper (advanceMenu u 2 q base p) (sharedMenu base slots extra) := by
  have upper := twoUpper_of_caps le core
  constructor
  · intro g hg j hj
    rw [sharedMenu, if_pos (Or.inl hj)]
    exact upper.base g hg j hj
  · intro g hg d hd x hx y hy
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · rw [show 4+16*d+4*x+0 = 4+4*(4*d+x) by omega]
      exact (upper.hits g hg (4*d+x) (by omega)).trans
        ((sharedMenu_root base slots extra).hits g hg (4*d+x) (by omega)).le
    · simp only [checkExtraCaps, List.all_eq_true, List.mem_range] at more
      have h := more (8*g+2*d+x) (by omega)
      rw [show (8*g+2*d+x)/8=g by omega, show (8*g+2*d+x)/2%4=d by omega,
        show (8*g+2*d+x)%2=x by omega,
        checkFieldCap_iff _ _ _ _ g (16*d+4*x+1) _ hg (by omega)] at h
      simp only [sparsePass_stage] at h
      rw [sharedMenu, if_neg (by omega), show (4+16*d+4*x+1-4)/16=d by omega,
        show (4+16*d+4*x+1-4)/4%4=x by omega,
        show 4+16*d+4*x+1=4+(16*d+4*x+1) by omega]
      exact (advance_mono u 2 q base p prev le g _).trans h

#print axioms shared_upper
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

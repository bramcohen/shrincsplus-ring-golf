import Uniform2754LightRootHits
import Uniform2754LightMenuBill

/-! UNTESTED. A proposed root menu may underestimate unused columns.
Take a pointwise minimum first to apply ordinary price monotonicity. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000

theorem ticketRoot_le_hits (u q : ℕ) (p base : Menu) (hits : ℕ → ℕ)
    (low : ∀ g < 6, ∀ j < 2, p g j ≤ base g j)
    (high : ∀ g < 6, ∀ d < 4, p g (4+16*d) ≤ hits (4*g+d)) :
    ticketRoot u q p ≤ ticketRoot u q (rootMenu base hits) := by
  let r := rootMenu base hits
  let small : Menu := fun g j => min (p g j) (r g j)
  have eq : ticketRoot u q p = ticketRoot u q small := by
    apply ticketRoot_support
    · intro g hg j hj
      have h : p g j ≤ r g j := by
        simp only [r, rootMenu, if_pos hj]
        exact low g hg j hj
      exact (min_eq_left h).symm
    · intro g hg d hd
      have h : p g (4+16*d) ≤ r g (4+16*d) := by
        unfold r
        rw [rootMenu, if_neg (by omega), show (4+16*d-4)/16=d by omega]
        exact high g hg d hd
      exact (min_eq_left h).symm
  rw [eq]
  have le : ∀ g j, small g j ≤ r g j := fun _ _ => min_le_right _ _
  simp only [ticketRoot, lightSumTo_eq]
  exact sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (FitMenu.ticket_mono le u 0 q (Paired.Duty.start (Reuse.origin l))))

#print axioms ticketRoot_le_hits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightRootUpper
import Uniform2754LightCapField
import Uniform2754LightSparsePass

/-! UNTESTED. A pointwise upper menu at index five suffices. No
stored chain entry or full stage check is needed at index six. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FitMenu

def checkRootCaps (u q : ℕ) (base upper : Menu) (hits : ℕ → ℕ) :=
  (List.range 24).all fun n =>
    checkFieldCap q (1000 * advanceUnit u 1 q 1) base
      (fun h w => 999 * sparsePass u 1 q upper h true w) (n/4) (16*(n%4)) (hits n)

theorem step_root_le_caps (u q : ℕ) (base p upper : Menu) (hits : ℕ → ℕ)
    (saved : ∀ g j, p g j ≤ upper g j)
    (checked : checkRootCaps u q base upper hits = true) :
    ticketRoot u q (advanceMenu u 1 q base p) ≤ ticketRoot u q (rootMenu base hits) := by
  apply ticketRoot_le_hits
  · intro g _ j hj
    simp only [advanceMenu, fit, if_pos (show j < 4 by omega), le_refl]
  · intro g hg d hd
    simp only [checkRootCaps, List.all_eq_true, List.mem_range] at checked
    have hit := checked (4*g+d) (by omega)
    rw [show (4*g+d)/4=g by omega, show (4*g+d)%4=d by omega,
      checkFieldCap_iff _ _ _ _ g (16*d) _ hg (by omega), fit_tag_le_iff] at hit
    rw [advanceMenu, fit_tag_le_iff]
    intro h w hw group slot
    have bound := hit h w hw group slot
    rw [sparsePass_stage] at bound
    rcases bound with zero | cap
    · exact Or.inl zero
    refine Or.inr (le_trans (Nat.mul_le_mul_left 999 ?_) cap)
    rw [stageCost_eq, stageCost_eq]
    exact sum_le_sum fun n _ => slice_mono saved u 1 q w h true n

theorem root_le_of_caps (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (upper : Menu) (hits : ℕ → ℕ)
    (saved : ∀ g j, chain u q base L 5 g j ≤ upper g j)
    (checked : checkRootCaps u q (base 6) upper hits = true) :
    ticketRoot u q (chain u q base L 6) ≤ ticketRoot u q (rootMenu (base 6) hits) := by
  have step : chain u q base L 6 = advanceMenu u 1 q (base 6) (chain u q base L 5) :=
    (advanceMenu_eq u q 5 base L).symm
  rw [step]
  exact step_root_le_caps u q (base 6) _ upper hits saved checked

#print axioms root_le_of_caps
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

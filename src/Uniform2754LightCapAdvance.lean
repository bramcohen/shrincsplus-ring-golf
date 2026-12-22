import Uniform2754LightCapCheck
import Uniform2754LightMenuLeast
import Uniform2754LightSparsePass

/-! UNTESTED. An upper predecessor can replace the true predecessor
in each local multiplication check. The upper bound propagates through
the stage without dividing by an occupancy factor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

theorem advance_le_caps (u b q : ℕ) (base p r : Menu) (row : ℕ → ℕ)
    (le : ∀ g j, p g j ≤ r g j)
    (ok : ∀ h w, domain q w → withinCap q (1000 * advanceUnit u b q 1) base
      (fun a v => 999 * sparsePass u b q r a true v) row h w = true) :
    ∀ g j, advanceMenu u b q base p g j ≤ restore base row g j := by
  unfold advanceMenu
  apply fit_le_restore
  intro h w hw
  have bound := ok h w hw
  simp only [withinCap, decide_eq_true_eq, sparsePass_stage] at bound ⊢
  rcases bound with zero | upper
  · exact Or.inl zero
  refine Or.inr (le_trans (Nat.mul_le_mul_left 999 ?_) upper)
  rw [stageCost_eq, stageCost_eq]
  exact sum_le_sum fun n _ => slice_mono le u b q w h true n

#print axioms advance_le_caps
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

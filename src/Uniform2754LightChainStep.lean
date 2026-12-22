import Uniform2754LightMenuLeast

/-! UNTESTED. One generic step of the fitted chain: if the chain menu `m` is below some `next` and `p` passes
the `Stage` check of stage `7-(m+1)` against `next`, with `p` agreeing with the (positive) base on its first four
columns, then the fitted chain menu `m+1` is below `p`. Same argument as the load-three stage-five bound,
stated for any width, load and stage so that rows below five can reuse it. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000

namespace FitMenu

theorem chain_succ_le (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ) (m : ℕ) (next p : Menu)
    (pos : Positive (base (m+1))) (hd : 0 < 1000 * advanceUnit u (7-(m+1)) q 1)
    (le : ∀ g j, chain u q base L m g j ≤ next g j)
    (stage : Stage u (7-(m+1)) q p next)
    (same : ∀ g, ∀ j < 4, p g j = base (m+1) g j) :
    ∀ g j, chain u q base L (m+1) g j ≤ p g j := by
  rw [chain]
  refine fit_le _ pos hd p (fun g j hj => (same g j hj).symm) ?_
  intro h w hw
  have st := stage h w hw
  simp only [budget] at st
  have e : (1000 * advanceUnit u (7-(m+1)) q 1) * P q p h true w =
      1000 * (advanceUnit u (7-(m+1)) q 1 * P q p h true w) := by ring
  beta_reduce
  rw [e]
  refine le_trans (Nat.mul_le_mul_left 999 (sum_le_sum fun n _ => ?_)) st
  exact slice_mono le u (7-(m+1)) q w h true n

#print axioms chain_succ_le
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

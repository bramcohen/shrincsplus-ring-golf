import Uniform2754LightFlatPeak
import Uniform2754LightThreeRestart
import Uniform2754LightSparsePass

/-! UNTESTED. Start at the two-group terminal transition. Each later step reads the preceding menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def flatFit (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) :=
  restore p fun n => flatPeak q D f (n/64) (n%64)

theorem flatFit_eq (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (neutral : ∀ g, ∀ j < 4, p g j = S) :
    flatFit q D p f = fit q D p f := by
  unfold flatFit
  apply restore_eq
  intro g hg t ht
  rw [show (64*g+t)/64 = g by omega, show (64*g+t)%64 = t by omega,
    flatPeak_eq q D p f neutral g t hg ht]

def flatRun (u : ℕ) (base : ℕ → Menu) : ℕ → Menu
  | 0 => flatFit 3 (1000 * advanceUnit u 6 3 1) (base 1)
      (fun h w => 999 * _root_.Uniform2754.LightCost.sumTo (threeCost u 6 w h true) 4)
  | n+1 =>
    let b := 7-(1+n+1)
    let prev := flatRun u base n
    flatFit 3 (1000 * advanceUnit u b 3 1) (base (1+n+1))
      (fun h w => 999 * sparsePass u b 3 prev h true w)

theorem flatRun_eq (u : ℕ) (base : ℕ → Menu)
    (neutral : ∀ m g, ∀ j < 4, base m g j = S) (n : ℕ) :
    flatRun u base n = threeMenus u base (n+1) := by
  rw [threeMenus]
  induction n with
  | zero =>
    rw [flatRun, resumeMenu, threeStep, liveFit_eq, flatFit_eq _ _ _ _ (neutral 1)]
  | succ n ih =>
    simp only [flatRun, resumeMenu, liveStep, liveFit_eq, ih, sparsePass_stage]
    exact flatFit_eq _ _ _ _ (neutral (1+n+1))

#print axioms flatRun_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightLiveField
import Uniform2754LightMenuCache

/-! UNTESTED. Supply the evaluator as a whole menu, including the
base columns and the zero extension outside the 384 tag slots. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def liveFit (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) : Menu :=
  restore p fun n => liveField (need q D p f) q (n/64) (n%64)

theorem liveFit_eq (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) :
    liveFit q D p f = fit q D p f := by
  unfold liveFit
  apply restore_eq
  intro g hg t ht
  rw [show (64*g+t)/64 = g by omega, show (64*g+t)%64 = t by omega,
    liveField_eq _ q g t hg ht, fit, if_neg (by omega)]

#print axioms liveFit_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

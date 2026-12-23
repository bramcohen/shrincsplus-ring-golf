import Uniform2754LightCapCheck
import Uniform2754LightLiveField

/-! UNTESTED. The maximum is over failure bits, even when the
underlying requirement is large. Empty fields accept every cap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def capFailure (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (a : ℕ) (h : Bool) (w : Window) : ℕ :=
  let v := factor q D p h w
  if v = 0 ∨ f h w ≤ a * v then 0 else 1

def checkFieldCap (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a : ℕ) :=
  liveField (capFailure q D p f a) q g t == 0

theorem checkFieldCap_iff (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (g t a : ℕ) (hg : g < 6) (ht : t < 64) :
    checkFieldCap q D p f g t a = true ↔ fit q D p f g (4+t) ≤ a := by
  have fail (h : Bool) (w : Window) :
      capFailure q D p f a h w ≤ 0 ↔
        factor q D p h w = 0 ∨ f h w ≤ a * factor q D p h w := by
    unfold capFailure
    dsimp only
    split
    · rename_i yes
      exact iff_of_true le_rfl yes
    · rename_i no
      exact iff_of_false (by decide) no
  rw [checkFieldCap, beq_iff_eq, liveField_eq _ q g t hg ht, ← show ∀ n : ℕ, n ≤ 0 ↔ n = 0 from fun n => by omega,
    field_le, fit_tag_le_iff]
  simp only [fail]

#print axioms checkFieldCap_iff
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightLiveCache

/-! UNTESTED. A probe can stop storing tags at any checkpoint. Remaining
stages continue from the last restored menu without revisiting earlier ones. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace FitMenu

def resumeMenu (u q : ℕ) (base : ℕ → Menu) (start : ℕ) (p : Menu) : ℕ → Menu
  | 0 => p
  | n+1 => liveStep u (7-(start+n+1)) q (base (start+n+1))
      (resumeMenu u q base start p n)

theorem CacheThrough.resume_eq {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {start : ℕ} (ok : CacheThrough u q base L tags start) (n : ℕ) :
    resumeMenu u q base start (cached base tags start) n = chain u q base L (start+n) := by
  induction n with
  | zero => exact ok.exact start le_rfl
  | succ n ih =>
    rw [resumeMenu, ih, liveStep, liveFit_eq]
    exact advanceMenu_eq u q (start+n) base L

#print axioms CacheThrough.resume_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

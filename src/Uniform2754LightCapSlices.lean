import Uniform2754LightCapAdvance
import Uniform2754LightCachedChain
import Uniform2754LightDotSlices

/-! UNTESTED. Check each initial count separately. Stored tags may
overestimate the fitted prices at any stage of the prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FitMenu

def capSlice (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ) (k : ℕ) :=
  windowSlice q k fun w => withinCap q D p f row false w && withinCap q D p f row true w

theorem capSlice_sound {q D : ℕ} {p : Menu} {f : Bool → Window → ℕ} {row : ℕ → ℕ}
    (ok : ∀ k ≤ q, capSlice q D p f row k = true) :
    ∀ h w, domain q w → withinCap q D p f row h w = true := by
  intro h w hw
  unfold capSlice at ok
  have both := windowSlice_sound ok w hw
  rw [Bool.and_eq_true] at both
  cases h
  · exact both.1
  · exact both.2

structure CapsThrough (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) (stop : ℕ) : Prop where
  last : ∀ k ≤ q, capSlice q (4000 * 2^144) (base 0)
    (fun h w => L h w * H q) (tags 0) k = true
  next : ∀ m < stop, ∀ k ≤ q,
    capSlice q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
      (fun h w => 999 * sparsePass u (7-(m+1)) q (cached base tags m) h true w)
      (tags (m+1)) k = true

theorem CapsThrough.bound {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ} (ok : CapsThrough u q base L tags stop)
    (m : ℕ) (hm : m ≤ stop) : ∀ g j, chain u q base L m g j ≤ cached base tags m g j := by
  induction m with
  | zero =>
    rw [chain]
    exact fit_le_restore _ _ _ _ _ (capSlice_sound ok.last)
  | succ m ih =>
    rw [← advanceMenu_eq]
    exact advance_le_caps _ _ _ _ _ _ _ (ih (by omega)) (capSlice_sound (ok.next m (by omega)))

#print axioms CapsThrough.bound
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightTagDomain

/-! UNTESTED. No tag equality or window test remains in the inner loop.
All bounds are enforced by the four ranges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 3400000
namespace FitMenu

def liveField (f : Bool → Window → ℕ) (q g t : ℕ) :=
  peakRange (g%3) (groupEnd q g) fun k =>
    peakRange (tagMin (t/16)) (q-k) fun x =>
      peakRange (tagMin (t/4%4)) (q-k-x) fun y =>
        peakRange (tagMin (t%4)) (q-k-x-y) fun z =>
          f (decide (3 ≤ g)) (tagged t k x y z)

theorem liveField_eq (f : Bool → Window → ℕ) (q g t : ℕ) (hg : g < 6) (ht : t < 64) :
    liveField f q g t = field f q g (4+t) := by
  apply le_antisymm
  · simp only [liveField, peakRange_le]
    intro k kl ku x xl xu y yl yu z zl zu
    obtain ⟨hk, group⟩ := (group_range q k g hg).mp ⟨kl,ku⟩
    have hw := (tagged_domain q t k x y z ht).mpr ⟨by omega, xl, yl, zl⟩
    exact (field_le f q g (4+t) _).mp le_rfl _ _ hw group (tagged_tag t k x y z)
  · apply (field_le _ _ _ _ _).mpr
    intro h w hw group slot
    have flag : decide (3 ≤ g) = h := by
      rw [← group]
      cases h <;> simp [groupOf] <;> omega
    have recov : tagged t w.k w.x w.y w.z = w := by
      have eq := tagged_recover q w hw
      rwa [slot, show 4+t-4=t by omega] at eq
    have valid : domain q (tagged t w.k w.x w.y w.z) := by rwa [recov]
    obtain ⟨size, xl, yl, zl⟩ := (tagged_domain q t w.k w.x w.y w.z ht).mp valid
    obtain ⟨kl,ku⟩ := (group_range q w.k g hg).mpr ⟨by omega, by rwa [flag]⟩
    have bound : liveField f q g t ≤ liveField f q g t := le_rfl
    unfold liveField at bound
    rw [peakRange_le] at bound
    specialize bound w.k kl ku
    rw [peakRange_le] at bound
    specialize bound w.x xl (by omega)
    rw [peakRange_le] at bound
    specialize bound w.y yl (by omega)
    rw [peakRange_le] at bound
    specialize bound w.z zl (by omega)
    conv at bound =>
      lhs
      rw [flag, recov]
    exact bound

#print axioms liveField_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

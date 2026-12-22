import Uniform2754LightDotSlices

/-! UNTESTED. Transport tiled certificates without proving anything
about a table outside its domain. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse Reuse.Later
noncomputable section

private theorem range_valid {x t : ℕ} (h : t < tagRangeSize x) :
    t < 4 ∧ (x = 0 → t = 0) := by
  unfold tagRangeSize at h
  split at h <;> omega

theorem windowSlice_iff {q : ℕ} {P : Window → Bool} :
    (∀ k ≤ q, windowSlice q k P = true) ↔ ∀ w, domain q w → P w = true := by
  refine ⟨windowSlice_sound, ?_⟩
  intro ok k hk
  simp only [windowSlice, List.all_eq_true, List.mem_range]
  intro x hx y hy z hz tx htx ty hty tz htz
  obtain ⟨a, d⟩ := range_valid htx
  obtain ⟨b, e⟩ := range_valid hty
  obtain ⟨c, f⟩ := range_valid htz
  have size : k+x+y+z ≤ q := by omega
  exact ok ⟨k,x,y,z,tx,ty,tz⟩ ⟨size, a, b, c, d, e, f⟩

#print axioms windowSlice_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

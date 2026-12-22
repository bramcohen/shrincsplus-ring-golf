import Uniform2754LightPointRow

/-! UNTESTED. Later rounded rows require no lower witnesses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FitMenu

theorem CapsThrough.exactPrefix {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop n : ℕ} (ok : CapsThrough u q base L tags stop)
    (hn : n ≤ stop) (points : ℕ → ℕ → TagPoint)
    (last : checkPoints q (4000 * 2^144) (base 0)
      (fun h w => L h w * H q) (tags 0) (points 0) = true)
    (next : ∀ m < n, checkPoints q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
      (fun h w => 999 * sparsePass u (7-(m+1)) q (cached base tags m) h true w)
      (tags (m+1)) (points (m+1)) = true) :
    CacheThrough u q base L tags n := by
  refine ⟨checkTags_of_points ok.last last, ?_⟩
  intro m hm
  have row := checkTags_of_points (ok.next m (lt_of_lt_of_le hm hn)) (next m hm)
  simpa only [advanceMenu, sparsePass_stage] using row

#print axioms CapsThrough.exactPrefix
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

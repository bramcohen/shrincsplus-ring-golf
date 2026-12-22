import Uniform2754LightLiveCache

/-! UNTESTED. Earlier checkpoints can be sealed before any later
table exists. Extending the cache consumes one new local check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def appendTags (tags : ℕ → ℕ → ℕ) (stop : ℕ) (row : ℕ → ℕ) (m : ℕ) :=
  if m ≤ stop then tags m else row

theorem CacheThrough.append {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ} (ok : CacheThrough u q base L tags stop)
    (row : ℕ → ℕ)
    (step : checkTags row
      (liveStep u (7-(stop+1)) q (base (stop+1)) (cached base tags stop)) 0 384 = true) :
    CacheThrough u q base L (appendTags tags stop row) (stop+1) := by
  have keep (m : ℕ) (hm : m ≤ stop) : appendTags tags stop row m = tags m := if_pos hm
  have old : CacheThrough u q base L (appendTags tags stop row) stop := by
    constructor
    · rw [keep 0 (Nat.zero_le _)]
      exact ok.last
    · intro m hm
      rw [keep (m+1) hm, cached, keep m (Nat.le_of_lt hm)]
      exact ok.next m hm
  apply old.extend
  have fresh : appendTags tags stop row (stop+1) = row := if_neg (by omega)
  rw [fresh, cached, keep stop le_rfl]
  rw [liveStep, liveFit_eq] at step
  exact step

#print axioms CacheThrough.append
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightLiveFit
import Uniform2754LightCachedChain

/-! UNTESTED. Each step reads only one cached predecessor. The terminal
and transition tag checks use live occupancy ranges throughout. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

namespace FitMenu

def liveStep (u b q : ℕ) (base p : Menu) :=
  liveFit q (1000 * advanceUnit u b q 1) base (fun h w => 999 * stageCost u b q p h w)

theorem cacheThrough_of_live (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) (stop : ℕ)
    (last : checkTags (tags 0)
      (liveFit q (4000 * 2^144) (base 0) (fun h w => L h w * H q)) 0 384 = true)
    (next : ∀ m < stop, checkTags (tags (m+1))
      (liveStep u (7-(m+1)) q (base (m+1)) (cached base tags m)) 0 384 = true) :
    CacheThrough u q base L tags stop := by
  constructor
  · rwa [liveFit_eq] at last
  · intro m hm
    simpa only [liveStep, liveFit_eq, advanceMenu] using next m hm

#print axioms cacheThrough_of_live
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

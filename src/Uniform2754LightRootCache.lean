import Uniform2754LightRootHits
import Uniform2754LightLiveCache

/-! UNTESTED. Supply a predecessor identity from any verified route.
Only 24 entries of the final live transition are checked. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace FitMenu

theorem root_of_predecessor (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (prev : Menu) (hits : ℕ → ℕ)
    (saved : prev = chain u q base L 5)
    (ok : checkRootHits (liveStep u 1 q (base 6) prev) hits = true) :
    ticketRoot u q (chain u q base L 6) = ticketRoot u q (rootMenu (base 6) hits) := by
  have step : liveStep u 1 q (base 6) prev = chain u q base L 6 := by
    rw [saved, liveStep, liveFit_eq]
    exact advanceMenu_eq u q 5 base L
  rw [← step]
  refine ticketRoot_of_hits _ _ _ _ _ ?_ ok
  intro g _ j hj
  rw [liveStep, liveFit_eq, fit, if_pos (show j < 4 by omega)]

#print axioms root_of_predecessor
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

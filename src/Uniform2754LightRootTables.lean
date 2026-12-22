import Uniform2754LightTwoTagTable
import Uniform2754LightRootStep
import Uniform2754LightRootHits

/-! UNTESTED. A root-only probe can stop full cache checks at index
four. The last two menus need only 96 and 24 certified entries. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace FitMenu

theorem root_of_two_tables (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (prev : Menu) (slots hits : ℕ → ℕ)
    (saved : prev = chain u q base L 4)
    (middle : checkTwoTags (liveStep u 2 q (base 5) prev) slots = true)
    (last : checkRootHits (liveStep u 1 q (base 6) (twoTagMenu (base 5) slots)) hits = true) :
    ticketRoot u q (chain u q base L 6) = ticketRoot u q (rootMenu (base 6) hits) := by
  have step := sameTwoTags_of_check u q (base 5) prev slots middle
  have eq : advanceMenu u 2 q (base 5) prev = chain u q base L 5 := by
    rw [saved]
    exact advanceMenu_eq u q 4 base L
  rw [eq] at step
  have eq6 : advanceMenu u 1 q (base 6) (chain u q base L 5) = chain u q base L 6 :=
    advanceMenu_eq u q 5 base L
  rw [← eq6]
  rw [step.root u q (base 6)]
  rw [liveStep, liveFit_eq] at last
  apply ticketRoot_of_hits
  · intro g _ j hj
    rw [advanceMenu, fit, if_pos (show j < 4 by omega)]
  · exact last

#print axioms root_of_two_tables
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

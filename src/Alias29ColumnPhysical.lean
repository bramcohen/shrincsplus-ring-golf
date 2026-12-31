import Alias29ColumnWire
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Short2755.Primary.RootGame.Alias29.External.Experiment
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 10000
noncomputable section
abbrev Payload := Fin 8 × Fin 4096 × Fin 12 × Node × Node
def fillSite (w : Payload) : Site := ⟨w.1.val+1,w.2.1.val,w.2.2.1.val,w.2.2.2.1,w.2.2.2.2⟩
def siteBook : Finset Query := Finset.univ.image (Site.query ∘ fillSite)
attribute [local irreducible] siteBook
variable {D : Finset Query} (inc : siteBook ⊆ D)
theorem addressOK (v : Leaves) (j : TopSites) : (below v (tr 3) 9 0 j).ok :=
 ((below_ok v (tr 3) 9 0 (by decide) fits3).2 j).1.1
end
end Alias29.Shortage

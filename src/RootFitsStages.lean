import RootFitsMasks
namespace Short2755.Primary.RootGame.FitsCert.Masks
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option Elab.async false
variable (F : Frozen)
def offerAt (p : P) := F.offer (pos p) (tops (F.table (pos p)) (Offer.owners (pos p)) default)
structure Stages (a : Bad) : Prop where
 leaf : ∀ p, offerAt F p = none ↔ p ∈ a.leaf
 branch : ∀ p u, offerAt F p = some u →
  (F.upper (pos p) 0 u = none ↔ p.2 ∈ a.branch)
 tail : ∀ p u v, offerAt F p = some u → F.upper (pos p) 0 u = some v →
  (F.upper (pos p) 1 v = none ↔ p.2.2 ∈ a.tail)
 top : ∀ p u v w, offerAt F p = some u → F.upper (pos p) 0 u = some v →
  F.upper (pos p) 1 v = some w → F.upper (pos p) 2 w ≠ none
variable (a : Bad) (s : Stages F a)
include s in
include s in
end
end Short2755.Primary.RootGame.FitsCert.Masks

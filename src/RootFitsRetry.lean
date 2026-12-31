import RootFitsDraw
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
noncomputable section
set_option maxHeartbeats 400000
set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.auxLemma false
set_option maxRecDepth 2600
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.attempt Offer.decode Offer.failure Offer.position Scan.gate acceptSplit
structure Ordinary (F : Frozen) (a : Bad) : Prop where
 ok : ∀ p, failure F (pos p) = none ↔ p ∈ live a
 two : ∀ p, failure F (pos p) = some 2 → p.2.2 ∈ a.tail
 three : ∀ p, failure F (pos p) ≠ some 3
variable {F : Frozen} {a : Bad} {s : State}
attribute [local irreducible] live
end
end Short2755.Primary.RootGame.FitsCert

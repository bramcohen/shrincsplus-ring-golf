import RootFitsRetry
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option Elab.async false
namespace Masks
variable (F : Frozen)
def observed (p : P) := failure F (pos p)
def missing := univ.filter fun p => observed F p ≠ none
def tails := (univ.filter fun p => observed F p = some 2).image (fun p : P => p.2.2)
def branches := (univ.filter fun p => observed F p = some 1).image Prod.snd
def leaves := (missing F).filter fun p => p.2 ∉ branches F ∧ p.2.2 ∉ tails F
structure Caps : Prop where
 leaf : (leaves F).card ≤ 614407
 branch : (branches F).card ≤ 82
 tail : (tails F).card ≤ 2
structure Closed : Prop where
 branch : ∀ p q : P, observed F p = some 1 → p.2 = q.2 → observed F q ≠ none
 tail : ∀ p q : P, observed F p = some 2 → p.2.2 = q.2.2 → observed F q ≠ none
 top : ∀ p : P, observed F p ≠ some 3
attribute [local irreducible] Offer.failure live
end Masks
end
end Short2755.Primary.RootGame.FitsCert

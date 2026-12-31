import RootFitsMasks
import AllRows
import RetryBudget
import RootFitsRetry
import RootCountTilt
import RootOfferScan
namespace Short2755.Primary.RootGame.AllRows.KeyPrior
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K] (ν : Law K) (F : K → Frozen)
def good (k : K) := Masks.Caps (F k) ∧ Masks.Closed (F k)
def gate (k : K) : ℚ := if good F k then 1 else 0
omit [Fintype K] in
omit [Fintype K] in
variable (hp : 0 < ν.ev (gate F))
include hp in
variable {I D : Type} [Fintype I] [Fintype D] [Nonempty D] {α : Law I} {π : I → K × D}
variable (h : Assemble.projects α (prior ν D) π)
include h in
end
end Short2755.Primary.RootGame.AllRows.KeyPrior

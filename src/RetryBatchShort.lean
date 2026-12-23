import RetryScanGap
import ShortChanceAvg
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit hit loss rate

/-! UNTESTED. Batch form at fuel 2^25 under the original `Ordinary` premises: for any finite law over keys, the
expected probability that at most 2^41 requests of a key all succeed is at least 1 - 1/2^354, from
`ordinaryFailureShort` (per key ≤ 1/2^395) and `RootGame.batchShort`. -/

/-- UNTESTED. Averaged batch bound at fuel 2^25. -/
theorem batchFailureShort {K : Type} [Fintype K] (μ : Law K) (bad : K → Bad) (F : K → Frozen)
    (o : ∀ k, Ordinary (F k) (bad k)) (n : ℕ) (hn : n ≤ 2^41) :
    1 - μ.ev (fun k => (CountCert.play (F k) unitPay (2^25))^n) ≤ 1/2^354 :=
  RootGame.batchShort μ (fun k => CountCert.play (F k) unitPay (2^25)) n
    (fun k => (CountCert.play_unit (F k) (2^25)).1) (fun k => ordinaryFailureShort (o k)) hn

#print axioms batchFailureShort
end
end Short2755.Primary.RootGame.RetryBudget

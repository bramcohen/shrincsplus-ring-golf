import RetryScanGap
import RootGameRareUnion
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW CountCert
open Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-! UNTESTED. `rareUnion` for failure events whose marginals are the retry failure `1 - play F unitPay (2^25)` of
`ordinaryFailureShort`. No common law is asserted: the law `μ` and the events `E j` are given, together with the
marginal hypothesis `marginal`, which is the only link to the retry game. -/

variable {I J : Type} [Fintype I] [Fintype J]

/-- UNTESTED. At most 2^256 retry failure events, each of probability at most `1 - play (F j) unitPay (2^25)`
under `μ` for an ordinary frozen `F j`, have union probability at most 1/2^139. -/
theorem rareRetry (μ : Law I) (E : J → I → Prop) (F : J → Frozen) (a : J → Bad)
    (o : ∀ j, Ordinary (F j) (a j)) (hJ : Fintype.card J ≤ 2^256)
    (marginal : ∀ j, μ.ev (fun i => by classical exact if E j i then (1:ℚ) else 0) ≤
      1 - CountCert.play (F j) unitPay (2^25)) :
    μ.ev (fun i => by classical exact if ∃ j, E j i then (1:ℚ) else 0) ≤ 1/2^139 :=
  rareUnion μ E hJ fun j => (marginal j).trans (ordinaryFailureShort (o j))

#print axioms rareRetry
end
end Short2755.Primary.RootGame.RetryBudget

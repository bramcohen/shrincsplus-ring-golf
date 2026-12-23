import AllRowsRunAt
import RetryScanGap
import ShortChanceMany
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]
variable (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row)

/-! UNTESTED. `AllRows.batchFailure` at fuel 2^25 for the fuel-explicit prior: for a row of `tightTable`, the
probability that the whole batch succeeds is at least 1 - 1/2^354, from `massAt`, `CountCert.probability` and the
per-key short bound `ordinaryFailureShort`. No identification with the fuel 2^26 prior is made. -/

include o in
/-- UNTESTED. Batch failure at fuel 2^25. -/
theorem batchFailure25 (hw : w ∈ tightTable) :
    1-(prior ν (DrawsAt (2^25) w)).ev (eventAt F w (2^25)) ≤ 1/2^354 := by
  have hn : 2^40+w.cap ≤ 2^41 := by
    have h : ∀ r ∈ tightTable, 2^40+r.cap ≤ 2^41 := by decide +kernel
    exact h w hw
  rw [massAt ν bad F o w (2^25),CountCert.probability]
  apply sub_le_comm.mpr
  rw [←RootGame.const (layout ν bad).ν (1-1/2^354)]
  apply RootGame.mono
  intro k
  exact RetryBudget.manyShort _ _ (CountCert.play_unit (F k) (2^25)).1
    (RetryBudget.ordinaryFailureShort (o k)) hn

#print axioms batchFailure25
end
end Short2755.Primary.RootGame.AllRows

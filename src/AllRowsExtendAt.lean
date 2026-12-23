import AllRowsMarginalAt
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three cell)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

/-! UNTESTED. `AllRows.project` and `AllRows.extended` at fuel n+1: extending the success posterior `successfulAt`
by extra coordinates keeps the scan marginal against `CountCert.scansAt (n+1)`. -/

variable {K I : Type} [Fintype K] [Fintype I]

/-- UNTESTED. Readout of an extended state at fuel `m`. -/
def projectAt (F : K → Frozen) (w : Row) (m : ℕ) (x : StateAt K m w × I) := readoutAt F w m x.1

/-- UNTESTED. Extended scan marginal at fuel n+1. -/
theorem extendedAt (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
    (w : Row) (n : ℕ) (κ : StateAt K (n+1) w → Law I) :
    Assemble.scanMarginal (CountCert.scansAt ν bad F o (n+1)) w
      (Assemble.extend (successfulAt ν bad F o w n) κ) (projectAt F w (n+1)) := by
  intro g
  exact (Assemble.fst (successfulAt ν bad F o w n) κ (fun s => g (readoutAt F w (n+1) s))).trans
    (marginalAt ν bad F o w n g)

#print axioms extendedAt
end
end Short2755.Primary.RootGame.AllRows

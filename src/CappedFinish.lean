import RepairCap
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem finishCapped
    (cross : ℚ) (h : (∑ i ∈ range13, FullGuard.interactions i) ≤ cross) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (budget : outside range13 z + (∑ i ∈ range13, d i) +
      cross +
      (∑ i ∈ range13, FullGuard.cappedLedger i) ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  apply finishFromTraces q lo hi p z pos hz hm d priced _ game
  exact le_trans (add_le_add (add_le_add le_rfl h)
    (sum_le_sum fun i _ => (FullGuard.sandwich i).1)) budget

theorem saving :
    (∑ i ∈ range13, FullGuard.cappedLedger i) ≤ (∑ i ∈ range13, FullGuard.repairLedger i) :=
  sum_le_sum fun i _ => (FullGuard.sandwich i).2

#print axioms saving
#print axioms finishCapped
end
end Short2755.Primary.RootGame.Recover

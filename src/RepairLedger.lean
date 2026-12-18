import RepairCross
import TraceFinish
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared
variable (i : Fin 31)
def earlyRepair := TrioCross.amount i (fun B R =>
  repairSelf i B (Trio.full i B R) (TrioRepair.allowed i B R))
def lateRepair := TrioCross.amount i (fun B R =>
  repairSelf i B (TrioRepair.allowed i B R) (Trio.direct i B R))

def repairLedger :=
  if 16 ≤ load i ∧ load i ≤ 18 then
    TrioCross.amount i (repairCross i) + earlyRepair i + lateRepair i
  else TrioCross.amount i (cheaper i)

theorem repairLedgerBound : TrioCross.amount i (cheaper i) ≤ repairLedger i := by
  unfold repairLedger
  split
  · unfold earlyRepair lateRepair TrioCross.amount
    rw [←mul_add,←mul_add,←umean_add,←umean_add]
    apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
    apply umean_mono
    intro B
    rw [←umean_add,←umean_add]
    exact umean_mono fun R => repairSplit i B R
  · exact le_rfl

#print axioms repairLedgerBound
end
end Short2755.Primary.FullGuard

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

theorem finishFromLedger (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (budget : outside range13 z + (∑ i ∈ range13, d i) +
      (∑ i ∈ range13, FullGuard.interactions i) +
      (∑ i ∈ range13, FullGuard.repairLedger i) ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  apply finishFromTraces q lo hi p z pos hz hm d priced _ game
  exact le_trans (add_le_add le_rfl (sum_le_sum fun i _ => FullGuard.repairLedgerBound i)) budget

#print axioms finishFromLedger
end
end Short2755.Primary.RootGame.Recover

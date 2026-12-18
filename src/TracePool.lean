import TracePrice
import TrioBranchTerms

namespace Short2755.Primary.FullGuard
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
open RootGame RootGame.AllRows TrioCross
open Trio (Phys exceptional)
open Trio.Joint (internal)
noncomputable section

structure Prices (i : Fin 31) where
  seven : ℚ
  eight : ℚ
  wrap : ℚ
  nonneg : 0 ≤ seven
  ordered : seven ≤ eight
  wrapNN : 0 ≤ wrap
  exception : ∀ p, exceptional p → tracePrice i p ≤ wrap
  inside : ∀ p, ¬ exceptional p → internal p → tracePrice i p ≤ eight
  outsideSeam : ∀ p, ¬ exceptional p → ¬ internal p → tracePrice i p ≤ seven

def diagonal (i : Fin 31) (r : Prices i) :=
  Cells.weight Windows.G i * ActiveCert.size i *
    ((2034/2048)*(r.seven+3/2048*r.wrap) + (14/2048)*(r.eight+3/2048*r.wrap))

def interactions (i : Fin 31) :=
  TrioCross.amount i (allCoins keep i) +
    (TrioCross.amount i (step43 i keep) + TrioCross.amount i (step42 i keep) + TrioCross.amount i (through41 i keep))

theorem exactInteractions (i : Fin 31) : TrioCross.amount i (mixed i) = interactions i := by
  rw [splitInteractions, earlierAmount i keep]
  rfl

theorem pool (z : Row → ℚ) (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : Prices i, diagonal i r ≤ d i)
    (budget : outside range13 z + (∑ i ∈ range13, d i) +
      (∑ i ∈ range13, interactions i) +
      (∑ i ∈ range13, TrioCross.amount i (cheaper i)) ≤ 10704/10^6) :
    both tightG price + z tightG ≤ 10704/10^6 := by
  apply Recover.thirteen
  simp_rw [exactInteractions]
  apply le_trans _ budget
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
  apply sum_le_sum
  intro i hi
  obtain ⟨r, bound⟩ := priced i hi
  exact (fromTraces i (range13width i hi).1 r.nonneg r.ordered r.wrapNN
    r.exception r.inside r.outsideSeam).trans bound

#print axioms pool
end
end Short2755.Primary.FullGuard

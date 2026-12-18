import Extensions
import WideFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide Trio.Track.Price TrioCross.Window.Latest

theorem diagonalBound (i : Fin 31) (hi : i ∈ range13) :
    TrioCross.amount i (FullGuard.diagCost i) ≤ edgeAmount i := by
  obtain ⟨r,b⟩ := modelPrices pulsePrices i hi
  exact le_min ((FullGuard.fromTraces i (range13width i hi).1 r.nonneg r.ordered
    r.wrapNN r.exception r.inside r.outsideSeam).trans b) (pulseBound i (range13width i hi).1)

def extendedPrice (i : Fin 31) :=
  edgeAmount i + (FullGuard.retainedElse i + markFeeFace i) + FullGuard.repaired i

theorem extendedCell (i : Fin 31) (hi : i ∈ range13) :
    cell i price ≤ extendedPrice i := by
  have c := FullGuard.improved i (range13width i hi).1
  rw [FullGuard.exactInteractions] at c
  exact c.trans (add_le_add (add_le_add (diagonalBound i hi) (FullGuard.oneRow i hi))
    (FullGuard.repairOne i))

def extendedBill (s : Finset (Fin 31)) (z : Row → ℚ) :=
  outside range13 z + ∑ i ∈ s, min (ceiling i) (extendedPrice i)

theorem extendedRows (s : Finset (Fin 31)) (hs : s ⊆ range13) :
    (∑ i ∈ s, cell i price) ≤ ∑ i ∈ s, min (ceiling i) (extendedPrice i) :=
  sum_le_sum fun i hi => le_min (whole i) (extendedCell i (hs hi))

theorem extendedFirst (z : Row → ℚ) : both tightG price + z tightG ≤ extendedBill range13 z := by
  unfold extendedBill AllRows.outside
  linarith only [extendedRows range13 (Finset.Subset.refl _)]

theorem extendedLast (z : Row → ℚ) : outside nine z ≤ extendedBill four z := by
  have e : range13 = four ∪ nine := by decide +kernel
  have d : Disjoint four nine := by decide +kernel
  have sub : four ⊆ range13 := by decide +kernel
  unfold extendedBill AllRows.outside
  rw [e,sum_union d]
  linarith only [extendedRows four sub]

theorem extendedBudgets (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : extendedBill range13 z ≤ Small.budget)
    (late : extendedBill four z ≤ lateCap)
    (game : ∀ w ∈ tightTable, (w.lo ≤ q ∨ (w = tightG ∧ 380688 ≤ q)) →
      q ≤ w.hi → represented q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  have total := (extendedFirst z).trans hp
  exact allAt q p z pos hm total (wideAt z hz total out ((extendedLast z).trans late)) game zero one
#print axioms extendedBudgets
end
end Short2755.Primary.RootGame.CellChoice

import WideWeights
import AllBudgets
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
open Wide

def four : Finset (Fin 31) := univ.filter (fun i => 9 ≤ i.val ∧ i.val < 13)
def fourPrice (z : Row → ℚ) :=
  outside range13 z + ∑ i ∈ four, min (ceiling i) (splitCost edgeAmount i)

theorem fourBound (z : Row → ℚ) : outside nine z ≤ fourPrice z := by
  have e : range13 = four ∪ nine := by decide +kernel
  have d : Disjoint four nine := by decide +kernel
  have sub : four ⊆ range13 := by decide +kernel
  have h : (∑ i ∈ four, cell i price) ≤
      ∑ i ∈ four, min (ceiling i) (splitCost edgeAmount i) :=
    sum_le_sum fun i hi => le_min (whole i) (edgePaid i (sub hi))
  unfold fourPrice AllRows.outside
  rw [e,sum_union d]
  linarith only [h]

theorem wideAt (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ Small.budget)
    (out : outside range13 z ≤ restCap) (late : outside nine z ≤ lateCap)
    (w : Row) (hw : w ∈ tightTable) : both w price + z w ≤ Reserve.budget w := by
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨a,b,d,_⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left hp a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr d)
  have upper := mul_le_mul_of_nonneg_left late (sub_nonneg.mpr b)
  have disc := discountFor (fun i => i.val ≤ 8) (by intros; omega) w r h (nineBound w r h)
  unfold AllRows.outside at side upper
  unfold nine at upper
  linarith only [disc,hz w r h,main,side,upper,nineSpread w r h]

theorem widePrices (z : Row → ℚ) (hz : compatible z)
    (hp : amount48 z ≤ Small.budget)
    (out : outside range13 z ≤ restCap) (late : fourPrice z ≤ lateCap)
    (w : Row) (hw : w ∈ tightTable) : both w price + z w ≤ Reserve.budget w :=
  wideAt z hz ((edgeWhole z).trans ((ledger48 z).trans hp)) out ((fourBound z).trans late) w hw

theorem wideBudgets (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : amount48 z ≤ Small.budget)
    (late : fourPrice z ≤ lateCap)
    (game : ∀ w ∈ tightTable, (w.lo ≤ q ∨ (w = tightG ∧ 380688 ≤ q)) →
      q ≤ w.hi → represented q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  exact allAt q p z pos hm ((edgeWhole z).trans ((ledger48 z).trans hp)) (widePrices z hz hp out late) game zero one

#print axioms widePrices
#print axioms wideBudgets
end
end Short2755.Primary.RootGame.CellChoice

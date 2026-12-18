import WholeFinish
import FineRows
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track.Price
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option exponentiation.threshold 10000

def edgeAmount (i : Fin 31) := min (pulseAmount i) (refinedPulse i)

theorem edgePaid (i : Fin 31) (hi : i ∈ range13) :
    cell i price ≤ splitCost edgeAmount i := by
  have a := priced pulseAmount (modelPrices pulsePrices) i hi
  have b := FullGuard.improved i (range13width i hi).1
  rw [FullGuard.exactInteractions] at b
  have c : cell i price ≤ splitCost refinedPulse i :=
    b.trans (add_le_add (add_le_add (pulseBound i (range13width i hi).1) le_rfl) (FullGuard.sandwich i).1)
  rw [splitCost,edgeAmount]
  rcases le_total (pulseAmount i) (refinedPulse i) with e|e
  · rw [min_eq_left e];exact a
  · rw [min_eq_right e];exact c

theorem edgeWhole (z : Row → ℚ) :
    both tightG price + z tightG ≤ ledger edgeAmount ceiling z := by
  have sub : FullGuard.others ⊆ range13 :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have alg (x y t : ℚ) (h : y ≤ t) : x ≤ x-y+t := by linarith
  rw [ledger,AllRows.outside,FullGuard.regroup]
  apply alg
  exact add_le_add (sum_le_sum fun i hi => le_min (whole i) (edgePaid i (sub hi)))
    (le_add_of_le_of_nonneg (add_le_add (add_le_add (edgePaid 6 (by decide))
      (edgePaid 7 (by decide))) (edgePaid 8 (by decide))) (sub_nonneg.mpr FullGuard.pulseInteractions))

#print axioms edgeWhole
end
end Short2755.Primary.RootGame.CellChoice

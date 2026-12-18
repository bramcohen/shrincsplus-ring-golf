import FlowPrices
import FineFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Trio.Track.Price TrioCross
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (c s : Tables)

def quoted (i : Fin 31) :=
  let seven := max 0 (Trio.Track.rounded i c true)
  let eight := max seven (Trio.Track.rounded i c false)
  Cells.weight Windows.G i * Ledger.Terminal.ActiveCert.size i *
    combine seven eight (top i 0) (top i 1) (top i 2)

theorem quoteUpper (i : Fin 31) (h : validRow i c) : edgeAmount i ≤ quoted c i := by
  apply (min_le_right _ (refinedPulse i)).trans
  have a : (pulse i).seven ≤ max 0 (Trio.Track.rounded i c true) :=
    max_le_max le_rfl (roundedOrdinary i c h true)
  have b : (pulse i).eight ≤ max (max 0 (Trio.Track.rounded i c true)) (Trio.Track.rounded i c false) :=
    max_le_max a (roundedOrdinary i c h false)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Cells.nonneg _ _) (Ledger.Terminal.ActiveCert.positive i))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num))
    (mul_le_mul_of_nonneg_left b (by norm_num))) le_rfl

def combinedPairs :=
  (∑ i ∈ FullGuard.others, FullGuard.interactions i) +
    ((roundedAllowance 6 s + roundedAllowance 7 s + roundedAllowance 8 s) +
      ((pairedTotal 6 + pairedTotal 7 + pairedTotal 8 + FullGuard.three remaining41) + 352614/10^9))

theorem quoteCross (a : validSiblings 6 s) (b : validSiblings 7 s) (d : validSiblings 8 s) :
    FullGuard.pulseCross ≤ combinedPairs s := by
  exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add (roundedSiblingBound 6 s a)
    (roundedSiblingBound 7 s b)) (roundedSiblingBound 8 s d)) le_rfl)

def quotedG (z : Row → ℚ) :=
  ledger (quoted c) ceiling z + (combinedPairs s - FullGuard.pulseCross)

theorem quoteLedger (z : Row → ℚ) (reg : ∀ i ∈ range13, validRow i c)
    (a : validSiblings 6 s) (b : validSiblings 7 s) (d : validSiblings 8 s) :
    ledger edgeAmount ceiling z ≤ quotedG c s z := by
  apply le_trans _ (le_add_of_nonneg_right (sub_nonneg.mpr (quoteCross s a b d)))
  have h (i) (hi : i ∈ range13) : splitCost edgeAmount i ≤ splitCost (quoted c) i :=
    add_le_add (add_le_add (quoteUpper c i (reg i hi)) le_rfl) le_rfl
  have sub : FullGuard.others ⊆ range13 :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  exact add_le_add le_rfl (add_le_add
    (sum_le_sum fun i hi => min_le_min le_rfl (h i (sub hi)))
    (add_le_add (add_le_add (add_le_add (h 6 (by decide)) (h 7 (by decide))) (h 8 (by decide))) le_rfl))

#print axioms quoteLedger
end
end Short2755.Primary.RootGame.CellChoice

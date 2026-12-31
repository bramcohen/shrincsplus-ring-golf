import FlowCanonical
import FlowWhole
import FlowScale
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Trio.Track.Price TrioCross
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Amplify
open Trio.Track.Block.Flow
variable (e : ℕ → ℕ) (scale : ℕ) (hs : 0 < scale)
def ordinary (i : Fin 31) (b : Bool) :=
  adjusted e (load i) (canonical scale hs (load i) b
    (amplified e (Block.pulseKernel (load i) b)) (Both.curve i))
def twin (i : Fin 31) (b : Bool) :=
  adjusted e (load i) (canonical scale hs (load i) b
    (amplified e (Sibling.pulseKernel (load i) b)) (Sibling.lastCurve i))

theorem ordinaryUpper (i : Fin 31) (b : Bool) : Both.pulseRaw i b ≤ ordinary e scale hs i b :=
  adjustedUpper e _ _ _ _ _ (fitsCanonical scale hs _ _ _ _)
theorem twinUpper (i : Fin 31) (b : Bool) : Sibling.twinRaw i b ≤ twin e scale hs i b :=
  adjustedUpper e _ _ _ _ _ (fitsCanonical scale hs _ _ _ _)

def joint (i : Fin 31) := Sibling.combined i (twin e scale hs i) (Sibling.borderFee i)
theorem jointUpper (i : Fin 31) : Sibling.twinAllowance i ≤ joint e scale hs i :=
  mixOrder i _ _ _ (twinUpper e scale hs i)

def quoted (i : Fin 31) :=
  let seven := max 0 (ordinary e scale hs i true)
  let eight := max seven (ordinary e scale hs i false)
  Cells.weight Windows.G i * Ledger.Terminal.ActiveCert.size i *
    combine seven eight (Price.top i 0) (Price.top i 1) (Price.top i 2)

theorem quoteUpper (i : Fin 31) : edgeAmount i ≤ quoted e scale hs i := by
  apply (min_le_right _ (refinedPulse i)).trans
  have a : (pulse i).seven ≤ max 0 (ordinary e scale hs i true) :=
    max_le_max le_rfl (ordinaryUpper e scale hs i true)
  have b : (pulse i).eight ≤ max (max 0 (ordinary e scale hs i true)) (ordinary e scale hs i false) :=
    max_le_max a (ordinaryUpper e scale hs i false)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Cells.nonneg _ _) (Ledger.Terminal.ActiveCert.positive i))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num))
    (mul_le_mul_of_nonneg_left b (by norm_num))) le_rfl

def combinedPairs :=
  (∑ i ∈ FullGuard.others, FullGuard.interactions i) +
    ((joint e scale hs 6 + joint e scale hs 7 + joint e scale hs 8) +
      ((pairedTotal 6 + pairedTotal 7 + pairedTotal 8 + FullGuard.three remaining41) + 352614/10^9))

theorem quoteCross :
    FullGuard.pulseCross ≤ combinedPairs e scale hs := by
  exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add (jointUpper e scale hs 6)
    (jointUpper e scale hs 7)) (jointUpper e scale hs 8)) le_rfl)

def quotedG (z : Row → ℚ) :=
  ledger (quoted e scale hs) ceiling z + (combinedPairs e scale hs - FullGuard.pulseCross)

theorem quoteLedger (z : Row → ℚ)
    :
    ledger edgeAmount ceiling z ≤ quotedG e scale hs z := by
  apply le_trans _ (le_add_of_nonneg_right (sub_nonneg.mpr (quoteCross e scale hs)))
  have h (i) (_hi : i ∈ range13) : splitCost edgeAmount i ≤ splitCost (quoted e scale hs) i :=
    add_le_add (add_le_add (quoteUpper e scale hs i) le_rfl) le_rfl
  have sub : FullGuard.others ⊆ range13 :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  exact add_le_add le_rfl (add_le_add
    (sum_le_sum fun i hi => min_le_min le_rfl (h i (sub hi)))
    (add_le_add (add_le_add (add_le_add (h 6 (by decide)) (h 7 (by decide))) (h 8 (by decide))) le_rfl))

#print axioms quoteLedger
end Amplify
end
end Short2755.Primary.RootGame.CellChoice

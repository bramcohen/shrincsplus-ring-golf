import PulseFinish
import RootSizeLedger
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option exponentiation.threshold 10000

def localCost (r : RootIndividual.Rule) (i : Fin 31) :=
  Cells.weight Windows.G i * RootIndividual.localCharge r i

theorem validRule (r : RootIndividual.Rule) (h : RootIndividual.Valid r) (i : Fin 31) :
    cell i price ≤ localCost r i :=
  mul_le_mul_of_nonneg_left (RootIndividual.row_le r h i) (Cells.nonneg _ _)

def ceiling (i : Fin 31) := min (RootSize.costG i)
  (min (localCost RootIndividual.trimmed i) (localCost RootIndividual.viaMoments i))
theorem whole (i : Fin 31) : cell i price ≤ ceiling i := by
  exact le_min ((validRule _ RootSize.valid i).trans
    (mul_le_mul_of_nonneg_left (RootSize.vector i) (Cells.nonneg _ _)))
    (le_min (validRule _ RootIndividual.trimmed_valid i) (validRule _ RootIndividual.moments_valid i))

def splitCost (d : Fin 31 → ℚ) (i : Fin 31) :=
  d i + FullGuard.interactions i + FullGuard.cappedLedger i

theorem priced (d : Fin 31 → ℚ)
    (hd : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (i : Fin 31) (hi : i ∈ range13) : cell i price ≤ splitCost d i := by
  obtain ⟨r,b⟩ := hd i hi
  have c := FullGuard.improved i (range13width i hi).1
  rw [FullGuard.exactInteractions] at c
  exact c.trans (add_le_add (add_le_add ((FullGuard.fromTraces i (range13width i hi).1 r.nonneg r.ordered
    r.wrapNN r.exception r.inside r.outsideSeam).trans b) le_rfl) (FullGuard.sandwich i).1)

def central (d : Fin 31 → ℚ) :=
  splitCost d 6 + splitCost d 7 + splitCost d 8 +
    (FullGuard.pulseCross - ∑ i ∈ range13, FullGuard.interactions i)

theorem core (d : Fin 31 → ℚ)
    (hd : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i) :
    cell 6 price + cell 7 price + cell 8 price ≤ central d :=
  le_add_of_le_of_nonneg (add_le_add (add_le_add (priced d hd 6 (by decide)) (priced d hd 7 (by decide)))
    (priced d hd 8 (by decide))) (sub_nonneg.mpr FullGuard.pulseInteractions)

def ledger (d w : Fin 31 → ℚ) (z : Row → ℚ) :=
  outside range13 z + ((∑ i ∈ FullGuard.others, min (w i) (splitCost d i)) + central d)

theorem choose (z : Row → ℚ) (d w : Fin 31 → ℚ)
    (hd : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (hw : ∀ i ∈ FullGuard.others, cell i price ≤ w i) :
    both tightG price + z tightG ≤ ledger d w z := by
  have sub : FullGuard.others ⊆ range13 :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have alg (x y t : ℚ) (h : y ≤ t) : x ≤ x-y+t := by linarith
  rw [ledger,AllRows.outside,FullGuard.regroup]
  apply alg
  exact add_le_add (sum_le_sum fun i hi => le_min (hw i hi) (priced d hd i (sub hi))) (core d hd)

theorem wholePulse (z : Row → ℚ) :
    both tightG price + z tightG ≤ ledger pulseAmount ceiling z :=
  choose z pulseAmount ceiling (modelPrices pulsePrices) (fun i _ => whole i)

#print axioms wholePulse
#print axioms whole
#print axioms choose
end
end Short2755.Primary.RootGame.CellChoice

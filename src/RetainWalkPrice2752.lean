import RetainRoot2752
import RetainMarked2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def widthPrice (D : Books) (S : Thresholds) (t : Fin 28) (p : ℕ) (i : Fin 3) : ℚ :=
  Load.commonPrice i t * (Load.unitCap i *
    ((evalNumerator D gridUnit i (t.val+1) (S i t).1 (S i t).2 p : ℚ) /
      (divisor gridUnit i (t.val+1) p : ℚ)))

def walkPrice (D : Books) (S : Thresholds) (t : Fin 28) : ℚ :=
  ∑ p ∈ range 7, (∑ i, widthPrice D S t p i) * 10^6

theorem walkPrice_eq (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1) :
    (∑ p ∈ range 8, subtotal D S t p) = walkPrice D S t := by
  rw [subtotal_seven]
  unfold walkPrice
  refine sum_congr rfl fun p hp => ?_
  rw [subtotalPositions _ _ _ _ ht (mem_range.mp hp)]
  simp only [widthPrice, evalNumerator_eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

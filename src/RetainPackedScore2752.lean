import RetainCommonWidth2752
import RetainTableReaders2752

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

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep
open Bulk.Capped (grid)
open Sources.WalkDots (factored_eq)

def packedScore (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3) :=
  RetainPacked2752.Products.commonScore (setup S t i) sixRows (packedTables (t.val+1) H)

theorem packedScore_eq (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3) :
    packedScore H S t i = exactScore S t i := by
  rw [packedScore, packedTables_eq, exactScore]

theorem packedWidth (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (h : packedScore H S t i ≤ exactTarget t i) :
    Walk2752.widthCost S t i ≤ (RetainRefinedCaps2752.widthTicks (t.val+1) i : ℚ)/10^9 := by
  rw [packedScore_eq] at h
  exact exactWidth S t i h

theorem packedJoined (H : Fin 3 → ReaderHints) (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (h : ∀ i, packedScore (H i) S t i ≤ exactTarget t i) : joined t ≤ refinedCap t := by
  apply exactJoined S t ht structural
  intro i
  rw [← packedScore_eq (H i)]
  exact h i

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

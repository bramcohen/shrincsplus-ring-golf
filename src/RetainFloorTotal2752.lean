import RetainLoadStructure2752
import RetainFloorScore2752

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
open Bulk.Capped (grid validated)

theorem floorTotal (S : Thresholds) (H : Fin 28 → Fin 3 → ReaderHints)
    (three : measured 2 ≤ 350957700/10^9)
    (four : measured 3 ≤ 54626071/10^9)
    (five : measured 4 ≤ 976935797/10^9)
    (ok : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid S t)
    (store : ∀ t : Fin 28, 19 ≤ t.val → Reuse.ready grid S t)
    (prices : ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i, floorScore (H t i) (loadCuts S t) t i ≤ exactTarget t i) :
    dutyPrice (naturalDeck gridUnit) ≤ 114847216979 / 10^9 := by
  refine measuredRows three four five ?_
  intro t ht
  exact floorJoined (H t) (loadCuts S t) t ht (loadStructure S t ht (ok t) (store t)) (prices t ht)

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

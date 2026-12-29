import RetainFloorTotal2752
import RetainUpperTarget2752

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

def highCuts : Thresholds := fun i t =>
  let q := t.val + 1
  let a := widthAtom i * Load.pooled i.val q
  let charge := fun v : ℕ => (10000 * widthDen * v + a - 1) / a
  (charge ((Event.width i)^q), charge (2^192))

def automaticHints : ReaderHints where
  front := fun _ _ _ _ _ _ _ _ => []
  rear := fun _ _ _ _ _ => []
  four := fun _ _ _ _ _ => []

def replayScore (t : Fin 28) (i : Fin 3) :=
  floorScore automaticHints (loadCuts highCuts t) t i

theorem replayScore_eq (H : ReaderHints) (t : Fin 28) (i : Fin 3) :
    replayScore t i = floorScore H (loadCuts highCuts t) t i := by
  rw [replayScore, floorScore_eq, floorScore_eq]

def withinPublished (t : Fin 28) (i : Fin 3) : Prop := replayScore t i ≤ upper t i

theorem replayTarget (t : Fin 28) (ht : 6 ≤ t.val+1) (i : Fin 3)
    (h : withinPublished t i) :
    floorScore automaticHints (loadCuts highCuts t) t i ≤ exactTarget t i :=
  Nat.le_trans h (upper_le t ht i)

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

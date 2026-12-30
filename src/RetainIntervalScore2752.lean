import RetainRankPlan2752
import RetainRankSupport2752
import RetainMaskRows2752
import RetainOrdinaryPass2752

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
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep
open Bulk.Capped (grid)
open Sources.WalkDots (factored_eq)
open RetainPacked2752 RetainPacked2752.Products RetainPacked2752.FloorLane RetainBatch2752

def intervalScore (H : ReaderHints) (t : Fin 28) (i : Fin 3) :=
  let s := setup (loadCuts highCuts t) t i
  let F := MaskRows.price s.u s.q
    (Sources.WalkDots.reverseFee s.q sixRows (packedTables (t.val+1) H))
  Products.multiplier s.u s.q 7 * RetainPacked2752.initial s (F true) +
    RetainBatch2752.value (RetainPacked2752.priceAt (F false)) (groupedFinal s)

theorem intervalScore_eq (H : ReaderHints) (t : Fin 28) (i : Fin 3) :
    intervalScore H t i = replayScore t i := by
  have hq : (setup (loadCuts highCuts t) t i).q ≤ 28 := Nat.succ_le_of_lt t.isLt
  rw [← groupedScore_eq H]
  simp only [intervalScore, groupedScore, MaskRows.price_eq (RetainRankAxes2752.allBooks 7) _ _ hq]

theorem intervalCheck (H : ReaderHints) (t : Fin 28) (i : Fin 3)
    (h : intervalScore H t i ≤ upper t i) : withinPublished t i := by
  rw [intervalScore_eq] at h
  exact h

def sparseHints (q : Nat) : ReaderHints where
  front := fun _ _ _ _ _ D _ s => RetainRankPlan2752.hint D s.root (WarmChain2752.fees s)
  rear := fun _ _ _ D s => RetainRankPlan2752.hint D s.root (WarmChain2752.fees s)
  four := fun l m _ D i =>
    RetainRankPlan2752.hint D (RetainRearFields2752.root q (Ordinary2754.cap q) i.val
      (RetainShiftPack2752.actual q l m)) (RetainShiftPack2752.fees q i.val)

def sparseScore (t : Fin 28) (i : Fin 3) := intervalScore (sparseHints (t.val+1)) t i

theorem sparseCheck (t : Fin 28) (i : Fin 3) (h : sparseScore t i ≤ upper t i) :
    withinPublished t i :=
  intervalCheck (sparseHints (t.val+1)) t i h

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

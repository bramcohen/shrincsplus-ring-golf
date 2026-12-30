import RetainLaneInterval2752
import RetainDiagonalPrice2752
import RetainOrdinaryPass2752

namespace RetainPacked2752.LaneSupport
open FloorLane
set_option autoImplicit false

def pricedDiagonal (u q : Nat) (fee : Tariff) (fst : Bool) : Price := fun inc _ w =>
  let K := w.k + max w.x (minDegree q)
  if K ≤ q then
    add (fun r => FloorLane.factor q w.k r * add (fun l =>
      pay (incoming u 7 q w ((q+1)*l+(r-l)))
        (tags fun d => lastRow u q (clipped q fee) d inc fst w (r-l) l)) (r+1)) (q-K+1)
  else 0

theorem pricedDiagonal_eq (u q : Nat) (hq : q ≤ 28) (fee : Tariff) :
    pricedDiagonal u q fee = triangular u q fee := by
  rw [← diagonal_eq]
  funext fst inc flag w
  simp only [pricedDiagonal, clipped_eq q hq, diagonal]
  rfl

end RetainPacked2752.LaneSupport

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
  let F := LaneSupport.pricedDiagonal s.u s.q
    (Sources.WalkDots.reverseFee s.q sixRows (packedTables (t.val+1) H))
  Products.multiplier s.u s.q 7 * RetainPacked2752.initial s (F true) +
    RetainBatch2752.value (RetainPacked2752.priceAt (F false)) (groupedFinal s)

theorem intervalScore_eq (H : ReaderHints) (t : Fin 28) (i : Fin 3) :
    intervalScore H t i = replayScore t i := by
  have hq : (setup (loadCuts highCuts t) t i).q ≤ 28 := Nat.succ_le_of_lt t.isLt
  rw [← groupedScore_eq H]
  simp only [intervalScore, groupedScore, LaneSupport.pricedDiagonal_eq _ _ hq]

theorem intervalCheck (H : ReaderHints) (t : Fin 28) (i : Fin 3)
    (h : intervalScore H t i ≤ upper t i) : withinPublished t i := by
  rw [intervalScore_eq] at h
  exact h

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

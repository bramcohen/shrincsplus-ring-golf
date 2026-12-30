import RetainFreshDirect2752
import RetainRankSupport2752
import RetainRankLimbVector2752
import RetainOrdinaryBundle2752
import RetainThresholds2752

namespace RetainPacked2752.OrdinaryGate
open RetainBatch2752
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep (merged_scaled render_eq)
set_option autoImplicit false
set_option maxHeartbeats 900000

def merge (u d q : ℕ) (xs : Batch Output) (ys : Batch Entry) :=
  bundle rowIndex 26 (RankLimbs.shortVector u d q)
    (collectOld u d q xs ++ expand (freshColumns q) ys) ++ expand (regularRest u d q) xs

theorem merge_eq (u d q : ℕ) (hd : d ≤ 7) (hq : q ≤ 28) (F : Price)
    (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (merge u d q xs ys) = value (priceAt F) (merged u d q xs ys) := by
  have hdots (cs : Batch Column) :
      value (priceAt F) (bundle rowIndex 26 (RankLimbs.shortVector u d q) cs) =
      value (priceAt F) (renderRows u d q cs) :=
    by rw [RankLimbs.shortVector_eq RetainRankAxes2752.allBooks]; exact RankLimbs.rows_eq u d q F hd hq cs
  rw [merge, merged, append_eq, append_eq, hdots, render_eq u d q F hd hq,
    render_eq u d q F hd hq, append_eq, append_eq, collectOld_eq]

def groupedMass (s : Config) : ℕ → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
      radix stateIndex 27 (merge s.u b s.q (groupedMass s b)
        (scale (Products.multiplier s.u s.q b) (FreshDirect.fresh s b)))

theorem groupedMass_eq (s : Config) (hu : s.u ≤ 64) (hq : s.q ≤ 28)
    (b : ℕ) (hb : b ≤ 7) (F : Price) :
    value (priceAt F) (groupedMass s b) = value (priceAt F) (Products.common s b) := by
  induction b generalizing F with
  | zero => rw [groupedMass, Products.common]
  | succ b ih =>
    rw [groupedMass, Products.common]
    split
    · rfl
    rw [FreshDirect.fresh_eq, radix_eq, radix_eq, merge_eq _ _ _ (by omega) hq, Products.inject, cachedMerged_eq,
      merged_scaled _ _ _ _ F hu (by omega) hq, merged_scaled _ _ _ _ F hu (by omega) hq]
    exact congrArg (fun x => x + Products.multiplier s.u s.q b *
      value (freshPrice s.u b s.q F) (youngList s.u b s.q (mass s (b-1))))
      (ih (by omega) (fun inc _ w => ordinaryPrice s.u b s.q F (inc,w)))

end RetainPacked2752.OrdinaryGate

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

def groupedFinal (s : RetainPacked2752.Config) :=
  if s.u ≤ 64 ∧ s.q ≤ 28 then OrdinaryGate.groupedMass s 7 else Products.common s 7

theorem groupedFinal_eq (s : RetainPacked2752.Config) (F : RetainPacked2752.Price) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (groupedFinal s) =
      RetainBatch2752.value (RetainPacked2752.priceAt F) (finalMass s) := by
  rw [finalMass_eq, groupedFinal]
  split
  next ok => exact OrdinaryGate.groupedMass_eq s ok.1 ok.2 7 (by decide) F
  next => rfl

def groupedScore (H : ReaderHints) (t : Fin 28) (i : Fin 3) :=
  let s := setup (loadCuts highCuts t) t i
  let F := FloorLane.triangular s.u s.q
    (Sources.WalkDots.reverseFee s.q sixRows (packedTables (t.val+1) H))
  Products.multiplier s.u s.q 7 * RetainPacked2752.initial s (F true) +
    RetainBatch2752.value (RetainPacked2752.priceAt (F false)) (groupedFinal s)

theorem groupedScore_eq (H : ReaderHints) (t : Fin 28) (i : Fin 3) :
    groupedScore H t i = replayScore t i := by
  rw [replayScore_eq H, floorScore, reduced, groupedScore]
  simp only [groupedFinal_eq]

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

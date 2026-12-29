import RetainReverseFee2752
import RetainRankMass2752
import RetainFrontFloorBridge2752
import RetainFinalRows2752
import RetainPackedScore2752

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

theorem clears_factored (q : ℕ) (H : ReaderHints) (ledger : List (List ℕ)) :
    Clears q (factored q ledger (packedTables q H)) := by
  rw [packedTables_eq, factored_eq]
  intro d m r b s p y h D hd
  refine RetainPacked2752.Low.price_zero q (FloorLane.cut q r b m d) ledger (tables q) d m r b s p y h D hd ?_
  intro big a j ha _
  unfold FloorLane.cut at ha
  split at ha
  next ok =>
    change WideFinal.earlyBlock r q d b (LightMaskList.maskOf m) big a j = 0
    rw [WideFinal.earlyBlock_eq, WideFinal.front_cap ok.1 ok.2.1]
    exact RetainFrontFloor2752.grouped_zero ok.1 ok.2.1 ok.2.2 d m big j ha
  next => omega

def finalMass (s : RetainPacked2752.Config) :=
  if s.u ≤ 64 ∧ s.q ≤ 28 then RankDot.massAt s 7 else Products.common s 7

theorem finalMass_eq (s : RetainPacked2752.Config) (F : RetainPacked2752.Price) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (finalMass s) =
      RetainBatch2752.value (RetainPacked2752.priceAt F) (Products.common s 7) := by
  rw [finalMass]
  split
  next ok => exact RankDot.mass_eq s ok.1 ok.2 7 (by decide) F
  next => rfl

def reduced (s : RetainPacked2752.Config) (ledger : List (List ℕ)) (T : RetainPacked2752.Tables) :=
  let F := FloorLane.triangular s.u s.q (Sources.WalkDots.reverseFee s.q ledger T)
  Products.multiplier s.u s.q 7 * RetainPacked2752.initial s (F true) +
    RetainBatch2752.value (RetainPacked2752.priceAt (F false)) (finalMass s)

theorem reduced_eq (cfg : RetainPacked2752.Config) (ledger : List (List ℕ)) (H : ReaderHints) :
    reduced cfg ledger (packedTables cfg.q H) = commonScore cfg ledger (tables cfg.q) := by
  simp only [reduced, commonScore]
  rw [Sources.WalkDots.reverseFee_eq, finalMass_eq, FloorLane.triangular_eq, FloorLane.lane_eq (clears_factored cfg.q H ledger), packedTables_eq]

def floorScore (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3) :=
  reduced (setup S t i) sixRows (packedTables (t.val+1) H)

theorem floorScore_eq (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3) :
    floorScore H S t i = exactScore S t i := by
  unfold floorScore exactScore
  exact reduced_eq (setup S t i) sixRows H

theorem floorWidth (H : ReaderHints) (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (h : floorScore H S t i ≤ exactTarget t i) :
    Walk2752.widthCost S t i ≤ (RetainRefinedCaps2752.widthTicks (t.val+1) i : ℚ)/10^9 := by
  rw [floorScore_eq] at h
  exact exactWidth S t i h

theorem floorJoined (H : Fin 3 → ReaderHints) (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (h : ∀ i, floorScore (H i) S t i ≤ exactTarget t i) : joined t ≤ refinedCap t := by
  apply exactJoined S t ht structural
  intro i
  rw [← floorScore_eq (H i)]
  exact h i

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

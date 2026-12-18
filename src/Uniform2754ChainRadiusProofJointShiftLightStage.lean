import Uniform2754ChainRadiusProofJointShiftLightPack
import Uniform2754ChainRadiusProofJointShiftLightSafe
import Uniform2754ChainRadiusProofJointShiftFirstSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


def slotBits (q h : ℕ) (y : Marked) := 198 + h*(ageLimit q y + y.base.two)

def incoming (q u b h : ℕ) (y : Marked) (V : ℕ) (r : ℕ) : ℕ :=
  let bits := slotBits q h y
  AgeWords.read bits r (AgeWords.packed q bits (2*(den u b/4096)) (num u b) (ageLimit q y)
    y.base.two y.two V)

def Guard (u b h : ℕ) :=
  let x := 2*(den u b/4096)
  1+2*x+x ≤ 2^h ∧ 1+num u b+num u b ≤ 2^h

def Stored (q : ℕ) (v V : Marked → ℕ) :=
  ∀ y ∈ (allMarked q).image young, ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1,
    AgeWords.sample (V y) z t = v (withOld y z t)

theorem incomingEq (q u b h : ℕ) (y : Marked) (v V : Marked → ℕ)
    (hq : q ≤ 28) (hy : y ∈ (allMarked q).image young)
    (hg : Guard u b h) (hs : Stored q v V) :
    incoming q u b h y (V y) = groupedInput u b q v y := by
  rw [groupedInput,packedInputRead _ _ _ _ _ hy]
  funext r
  apply agePackedRead _ _ _ _ _ _ _ _ hy (hs y hy)
  have hs0 := agePacked u b q 0 (V y) v y hy (hs y hy)
  rw [pow_zero] at hs0
  rw [←hs0]
  exact lightBound _ _ _ _ _ _ _ _ (by unfold ageLimit;omega) hg.1 hg.2

def lightStage (C R h : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := slicedRoll C u q (fun k _ w => WideFinal.invoice C R i q d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    slicedCost C u b.val q (Paired.Duty.start y) false false (incoming q u b.val h y (V y)) G n

theorem lightStageEq (C R h : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (v V : Marked → ℕ) (hq : q ≤ 28) (hg : Guard (Event.width i) b.val h) (hs : Stored q v V) :
    lightStage C R h i q d b V = groupedStage C R i q d b v := by
  unfold lightStage groupedStage
  dsimp only
  refine sum_congr rfl fun y hy => ?_
  rw [incomingEq q _ _ h y v V hq hy hg hs]

#print axioms lightStageEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

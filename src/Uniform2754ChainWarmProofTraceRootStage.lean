import Uniform2754ChainWarmProofTraceRootRates
import Uniform2754ChainWarmProofTraceRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RootRates

def emit (K : PolicyRow) (l j : ℕ) (z : Bool) : Row :=
  if K 7 (initialMark l) then chooseRow K 6 ((rootKey (initialMark l)).next j (if z then 1 else 0))
  else .inr j

def quote (K : PolicyRow) (l j : ℕ) (z : Bool) (f : Row → ℚ) :=
  (wordLimb (digits l z) j : ℚ) / (2^500:ℕ) * f (emit K l j z)

theorem laneRead (u l j : ℕ) (z : Bool) (hl : l ≤ 28) (hj : j ≤ l) :
    lanes shelf (2^500) u 0 ∅ l 0 0 j z =
      (wordLimb (digits l z) j:ℚ) / (2^500:ℕ) := by
  rw [←paid u l j z hl hj]
  exact (priceEq shelf (2^500) u 6 ⟨l,0,0,0,0,0,0⟩ z j).symm

theorem peakZero (u l j : ℕ) (hl : l ≤ 28) (hj : j ≤ l) :
    majorant (lanes shelf (2^500) u) 6 l 0 j =
      (wordLimb (digits l false) j:ℚ) / (2^500:ℕ) +
      (wordLimb (digits l true) j:ℚ) / (2^500:ℕ) := by
  rw [←laneRead u l j false hl hj,←laneRead u l j true hl hj]
  apply le_antisymm
  · unfold majorant peak
    apply max_le (add_nonneg (chargedNN ..) (chargedNN ..))
    apply Finset.sup'_le
    intro t ht
    have z : t = 0 := by rw [mem_range] at ht;omega
    subst t
    exact le_rfl
  exact peakUpper _ (le_refl 0)

def closed (u q : ℕ) (K : PolicyRow) : SumAt Row := fun f =>
  ∑ l ∈ range (q+1), if l=0 then 0 else
    (seedMass u q l:ℚ)/(u:ℚ)^q * ∑ j ∈ range (l+1),
      (quote K l j false f + quote K l j true f)

theorem exactStage (u q k : ℕ) (K : PolicyRow) (hq : q ≤ 28) (hk : 0 < k) :
    push u k q (lanes shelf (2^500) u) K 6 (seed u q K) = closed u q K := by
  funext f
  unfold push rank arrive seed rootMix closed
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro l hl
  rw [mem_range] at hl
  by_cases z : l = 0
  · simp [z]
  simp only [if_neg z,seedMass,Nat.cast_mul, Nat.cast_pow]
  rw [←mul_assoc,mul_div_right_comm]
  congr 1
  rw [show (⟨⟨l,0,0,0⟩,0,0,0⟩ : Marked) = initialMark l by rfl]
  unfold chooseRow
  by_cases keep : K 7 (initialMark l)
  · rw [if_pos keep]
    try dsimp only
    rw [rootHead]
    · rw [if_pos hk]
      apply sum_congr rfl
      intro j hj
      change j ∈ range (l+1) at hj
      rw [mem_range] at hj
      simp only [quote,emit,if_pos keep]
      simp only [compress,initialMark,rootKey,show index 6 = 0 by rfl,Nat.add_zero]
      rw [laneRead u l j false (by omega) (by omega),laneRead u l j true (by omega) (by omega)]
      rfl
    intro n hn h
    split
    · apply sum_eq_zero
      intro j hj
      change j ∈ range (l+n+1) at hj
      rw [mem_range] at hj
      simp only [compress,initialMark,show index 6 = 0 by rfl]
      rw [Narrow.Root.noRootArrivals _ _ _ _ _ _ _ _ (by omega) hn (by omega) (by omega),
        Narrow.Root.noRootArrivals _ _ _ _ _ _ _ _ (by omega) hn (by omega) (by omega)]
      simp
    rfl
  rw [if_neg keep]
  try dsimp only
  simp only [initialMark]
  rw [RootClip.fallbackRoot _ _ _ _ l hq (by omega) hk]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [quote,emit,if_neg keep]
  rw [peakZero _ _ _ (by omega) (by omega),add_mul]

#print axioms exactStage

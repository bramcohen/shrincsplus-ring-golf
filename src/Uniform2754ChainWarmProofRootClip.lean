import Uniform2754ChainWarmProofColumnRoot
import Uniform2754ChainWarmProof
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


namespace RootClip

theorem liftHead (F : ℕ → ℚ) (a : ℚ) (n i : ℕ)
    (h : ∀ j, i < j → j ≤ i+n → F j = 0) :
    lift n a F i = F i := by
  induction n generalizing i with
  | zero => rw [liftZero]
  | succ n ih =>
    rw [liftSucc, ih i (by intros; apply h <;> omega),
      ih (i+1) (by intros; apply h <;> omega),h (i+1) (by omega) (by omega),mul_zero,add_zero]

theorem bandHead (F : ℕ → ℚ) (n t : ℕ) (ht : t ≤ n)
    (h : ∀ j, 0 < j → j ≤ n → F j = 0) :
    banded n t F = F 0 := by
  unfold banded
  rw [liftHead, liftHead]
  · intros;apply h <;> omega
  intro i hi hi'
  rw [liftHead,h i hi (by omega)]
  intros;apply h <;> omega

theorem rootMajor (unit u l n j : ℕ) (h : l+n ≤ 28) (hp : 0 < n) (hj : j ≤ l+n) :
    majorant (lanes shelf unit u) 6 l n j = 0 := by
  apply le_antisymm _ (peakNN ..)
  unfold peak
  apply max_le le_rfl
  apply Finset.sup'_le
  intro t ht
  rw [mem_range] at ht
  rw [show index 6 = 0 by rfl,
      Narrow.Root.noRootArrivals _ _ _ _ _ _ _ _ h hp (by omega) hj,
      Narrow.Root.noRootArrivals _ _ _ _ _ _ _ _ h hp (by omega) hj]
  simp

theorem fallbackRoot (unit u q k l : ℕ) (hq : q ≤ 28) (hl : l ≤ q) (hk : 0 < k)
    (F : ℕ → ℚ) :
    fallback q k l (majorant (lanes shelf unit u) 6 l) F =
       ∑ j ∈ range (l+1),majorant (lanes shelf unit u) 6 l 0 j * F j := by
  unfold fallback
  rw [bandHead _ _ _ (min_le_left ..)]
  · simp only [if_pos hk,Nat.add_zero]
  intro n hn h
  split
  · apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [rootMajor _ _ _ _ _ (by omega) hn (by omega),zero_mul]
  rfl

#print axioms fallbackRoot

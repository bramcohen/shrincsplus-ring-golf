import HeavySplit2752
import Uniform2754ChainOrderedProofCohort40
import Uniform2754ChainOrderedProofCohort44

/-! Extend the physical basket comparison to all positive loads.
At stop 44 the comparison concerns the sum before regrouping. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths LargePort
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Partial Reentry.Paired
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {n : ℕ} {p : Fin 44}

theorem weighted_occurrence (k : Fin 3) (q j : ℕ) :
    W k q * prob q (deepAt j k q) = outerWeight k q * occurrenceCost (deepAt j) k q := by
  have unit : occurrenceCost (deepAt j) k q = Load.unitCap k * prob q (deepAt j k q) := by
    unfold occurrenceCost prob
    exact avg_mul _ _
  rw [unit]
  unfold W weightW outerWeight
  simp only [mul_assoc]

theorem outer_nn (k : Fin 3) (q : ℕ) : 0 ≤ outerWeight k q := by
  unfold outerWeight Load.common
  positivity

theorem close_heavy (k : Fin 3) (hn : 0 < n) (lo : 40 ≤ p.val) :
    W k n * prob n (deepAt p.val k n) ≤ W k n * avg (Close.aggregate44 k p hn) := by
  rw [weighted_occurrence, show W k n = outerWeight k n * Load.unitCap k by
    unfold W outerWeight weightW; simp only [mul_assoc],mul_assoc (outerWeight k n)]
  apply mul_le_mul_of_nonneg_left _ (outer_nn k n)
  refine (Close.closeOuter k n lo).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  refine (Close.guardAt k hn lo x).trans ?_
  unfold Close.regionTotal Close.aggregate44
  refine sum_le_sum fun H _ => ?_
  dsimp only
  exact mul_le_mul_of_nonneg_left (Close.bySize _ lo) (probNN _)

theorem fourth_heavy (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (hi : p.val < 40)
    (m : Fin 9) (hm : m.val < 8) :
    outerWeight k n * _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ W k n * avg (Fourth.aggregate40 k p m hn) := by
  have ord : ordered p m := Or.inr (by rw [if_neg (by omega : ¬ p.val ≤ 35)]; omega)
  rw [show W k n = outerWeight k n * Load.unitCap k by
    unfold W outerWeight weightW; simp only [mul_assoc],mul_assoc (outerWeight k n) (Load.unitCap k)]
  apply mul_le_mul_of_nonneg_left _ (outer_nn k n)
  refine (Fourth.outerDraw k n hi ord).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  refine (Fourth.regionBound k hn m lo hi x).trans ?_
  unfold Fourth.atRegion Fourth.aggregate40
  refine sum_le_sum fun H _ => ?_
  dsimp only
  unfold Fourth.cohort40
  rw [← Fourth.folded]
  exact mul_le_mul_of_nonneg_left (Fourth.reindex _ ord lo hi (Fourth.innerNN _ _)) (probNN _)

#print axioms weighted_occurrence
#print axioms outer_nn
#print axioms close_heavy
#print axioms fourth_heavy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

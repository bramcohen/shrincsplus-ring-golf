import Uniform2754ChainLateProofDpPooledCore
import Uniform2754ChainPrefixProofOpenSix
import Uniform2753OpenCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem incompleteDates (k : Fin 3) (i : Fin 28) :
    acrossDates incomplete k i = incomplete 32 k i + incomplete 33 k i := by
  unfold acrossDates
  rw [← sum_subset (subset_univ ({32,33} : Finset (Fin 44))) (by
    intro j _ hj
    simp only [mem_insert, mem_singleton] at hj
    by_cases lo : 32 ≤ j.val
    · have hi : ¬ j.val < 34 := by omega
      simp [incomplete,hi]
    simp [lo])]
  rw [sum_insert (by decide), sum_singleton, if_pos (by decide), if_pos (by decide)]

theorem incompleteUpper :
    pooled incomplete = (∑ x ∈ upperCells, incomplete 32 x.1 x.2) +
      (∑ x ∈ upperCells, incomplete 33 x.1 x.2) := by
  rw [← sum_add_distrib, upperCells, sum_product]
  simp only [pooled, sum_filter, incompleteDates]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  by_cases hi : 7 ≤ i.val+1
  · simp [hi, show 3 ≤ i.val+1 by omega]
  by_cases lo : 3 ≤ i.val+1
  · simp only [lo, hi, if_true, if_false]
    rw [impossibleSix (p:=32) lo (by omega) (by decide) (by decide),
        impossibleSix (p:=33) lo (by omega) (by decide) (by decide), zero_add]
  simp [lo,hi]

#print axioms incompleteUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

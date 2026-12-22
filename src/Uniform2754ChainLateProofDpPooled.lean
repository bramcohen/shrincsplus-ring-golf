import Uniform2754ChainPrefixProofAggregate
import Uniform2754LateRowParts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

abbrev Component (α : Type) := Fin 44 → Fin 3 → Fin 28 → α

def acrossDates (f : Component ℚ) (k : Fin 3) (i : Fin 28) :=
  ∑ j : Fin 44, if 32 ≤ j.val then f j k i else 0

def pooled (f : Component ℚ) :=
  ∑ k : Fin 3, ∑ i : Fin 28, if 3 ≤ i.val+1 then acrossDates f k i else 0

theorem pooled_split :
    Edge.late * 10^6 * 2^20 = pooled direct + pooled projected + pooled incomplete := by
  rw [PooledRows.combined]
  unfold pooled
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  by_cases hi : 3 ≤ i.val+1
  · simp only [hi, if_true, acrossDates, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 32 ≤ j.val
    · simp only [PooledRows.charge, hj, if_true, splitCell]
    simp [PooledRows.charge,hj]
  have zero (j : Fin 44) : PooledRows.charge k i j = 0 := by
    unfold PooledRows.charge
    split
    · exact small j (by assumption) k i (by omega)
    rfl
  simp [hi,zero]

theorem pooled_le (f : Component ℚ) (q : Fin 3 → Fin 28 → ℕ)
    (cost : ∀ k (i : Fin 28), 3 ≤ i.val+1 → acrossDates f k i ≤ q k i) :
    pooled f ≤ ((∑ k, ∑ i, q k i : ℕ) : ℚ) := by
  simp only [pooled,Nat.cast_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
  split
  · exact cost k i (by assumption)
  exact Nat.cast_nonneg _

theorem pooled_rows (f : Component ℚ) (q : Component ℕ)
    (cost : ∀ j k i, Row j i → f j k i ≤ q j k i) :
    pooled f ≤ ((∑ k, ∑ i, ∑ j, if 32 ≤ j.val then q j k i else 0 : ℕ) : ℚ) := by
  apply pooled_le
  intro k i hi
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : 32 ≤ j.val
  · simp only [hj,if_true]
    exact cost j k i ⟨hj,hi⟩
  simp [hj]

/-- The direct deck may combine all dates before rounding. The incomplete
charge needs only one bound over the entire grid. -/
theorem pooledFitAt (D P I : ℚ) (d : pooled direct ≤ D) (p : pooled projected ≤ P)
    (inc : pooled incomplete ≤ I) (room : D + P + I ≤ batchedLateTicks) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  change Edge.late * 10^6 ≤ (batchedLateTicks:ℚ) / 2^20
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20), pooled_split]
  exact (add_le_add (add_le_add d p) inc).trans room

theorem pooledFit (D P I : ℚ) (d : pooled direct ≤ D) (p : pooled projected ≤ P)
    (inc : pooled incomplete ≤ I) (room : D + P + I ≤ 870209284) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  pooledFitAt D P I d p inc (room.trans batchedLegacy)

theorem pooled_projection {B : Budget} (fits : ProjFits B) :
    pooled projected ≤ ((∑ k, ∑ i, ∑ j, if 32 ≤ j.val then B.proj j k i else 0 : ℕ) : ℚ) :=
  pooled_rows projected B.proj fits

#print axioms pooledFit
#print axioms pooled_projection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

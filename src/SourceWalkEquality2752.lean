import SourceWalkReceipt2752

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
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open Bulk.Capped (grid)
namespace FixedUnit

/-! SourceLean2752.md. Equality version of the suffix argument in
RetainForward2752.forwardPrice for the fixed denominator recurrence. -/
variable (i : Fin 3) (q e t : ℕ)

theorem exact_step (b : Fin 11) (lo : 1 ≤ b.val) (hi : b.val ≤ 6)
    (F : Paired.Duty.Numeric.Kernel) :
    table i q e t b.val (ordinaryStep (Event.width i) b.val q F) +
      startStep grid gridUnit i q e t b F = table i q e t (b.val+1) F := by
  rw [startStep_eq _ _ _ _ _ _ _ hi]
  unfold table
  rw [show mass i q e t (b.val+1) F =
        mass i q e t b.val (ordinaryStep (Event.width i) b.val q F) +
        factor i q b.val * ingress grid i q e t b F by
          rw [mass,dif_pos ⟨lo,hi⟩],
      Nat.cast_add,add_div,rescale i q (positive_unit i q) b.val lo (by omega)]

theorem charges :
    (∑ p ∈ range 7, charge grid gridUnit i q e t p) =
      (total i q e t : ℚ) / populationUnit gridUnit i q 1 := by
  rw [← total_eq i q e t (positive_unit i q)]
  let A := table i q e t
  let suffix := walk 5 (Event.width i) q (terminal gridUnit i q false)
  let tail := fun n => A (7-n) (suffix n)
  let value := charge grid gridUnit i q e t
  have advance (n : ℕ) (hn : n < 6) : value (n+1) + tail (n+1) = tail n := by
    let j : Fin 11 := ⟨7-(n+1), by omega⟩
    have len : 7-(j.val+1) = n := by dsimp [j]; omega
    have idx : j.val+1 = 7-n := by dsimp [j]; omega
    have one : value (n+1) = startStep grid gridUnit i q e t j (suffix n) := by
      unfold value charge numerator
      rw [if_neg (Nat.succ_ne_zero n)]
      change ((stageTotal gridUnit i q j (encodeYoung q
        (prescribed grid (Event.width i) q e t (j.val-1))) : ℕ) : ℚ) /
        (divisor gridUnit i q (n+1) : ℚ) = _
      unfold stageTotal
      rw [len]
      <;> rfl
    have h := exact_step i q e t j (by dsimp [j]; omega) (by dsimp [j]; omega) (suffix n)
    rw [idx] at h
    rw [one, add_comm]
    exact h
  have bound (n : ℕ) (hn : n ≤ 6) :
      (∑ p ∈ range (n+1), value p) + tail n = value 0 + tail 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_assoc]
      rw [advance n (by omega),ih (by omega)]

  have hz : tail 6 = 0 := by
    change (mass i q e t 1 (suffix 6) : ℚ) / populationUnit gridUnit i q 1 = 0
    simp [mass]
  have last := bound 6 le_rfl
  rw [hz,add_zero] at last
  exact last

theorem width_eq (S : Thresholds) (l : Fin 28) :
    Walk2752.widthCost S l i =
      (widthTotal l i (total i (l.val+1) (S i l).1 (S i l).2) : ℚ) /
        ((widthDen * populationUnit gridUnit i (l.val+1) 1 : ℕ) : ℚ) := by
  have each (p : ℕ) (hp : p ∈ range 7) := Terminal.piece_eq S l i p (mem_range.mp hp)
  rw [Walk2752.widthCost,sum_range_succ,Terminal.piece_last,add_zero,sum_congr rfl each,
    ← sum_mul,← Finset.mul_sum,← Finset.mul_sum,charges,Source2752.widthCost]

#print axioms exact_step
#print axioms charges
#print axioms width_eq
end FixedUnit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

import RetainPosition2752
import RetainRoot2752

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

abbrev Table := ℕ → Paired.Duty.Numeric.Kernel → ℚ

def ordinaryStep (u b q : ℕ) (F : Paired.Duty.Numeric.Kernel) : Paired.Duty.Numeric.Kernel :=
  fun i j w => ∑ n ∈ range (q+1),
    vectorCost 5 u b q w i j (incomingWord u b q w) F n

def startStep (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (b : Fin 11)
    (F : Paired.Duty.Numeric.Kernel) : ℚ :=
  let u := Event.width i
  let V := encodeYoung q (prescribed D u q e t (b.val-1))
  let z := ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) F n
  (z : ℚ) / ((2^192 * deckUnit R i q b : ℕ) : ℚ)

def charge (D : Books) (R : ℕ) (i : Fin 3) (q e t p : ℕ) : ℚ :=
  (numerator D R i q e t p : ℚ) / (divisor R i q p : ℚ)

/-- A table may round upward. The local test only uses a single block,
with the new mass entering after the young digits have been read. -/
structure ForwardBound (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (A : Table) : Prop where
  initial : ∀ F, 0 ≤ A 1 F
  step : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → ∀ F,
    A b.val (ordinaryStep (Event.width i) b.val q F) + startStep D R i q e t b F ≤ A (b.val+1) F

theorem forwardPrice (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (A : Table)
    (ok : ForwardBound D R i q e t A) :
    (∑ p ∈ range 7, charge D R i q e t p) ≤
      charge D R i q e t 0 + A 7 (terminal R i q false) := by
  let suffix := walk 5 (Event.width i) q (terminal R i q false)
  let tail := fun n => A (7-n) (suffix n)
  let value := charge D R i q e t
  have advance (n : ℕ) (hn : n < 6) : value (n+1) + tail (n+1) ≤ tail n := by
    let j : Fin 11 := ⟨7-(n+1), by omega⟩
    have len : 7-(j.val+1) = n := by dsimp [j]; omega
    have idx : j.val+1 = 7-n := by dsimp [j]; omega
    have one : value (n+1) = startStep D R i q e t j (suffix n) := by
      unfold value charge numerator
      rw [if_neg (Nat.succ_ne_zero n)]
      change ((stageTotal R i q j (encodeYoung q
        (prescribed D (Event.width i) q e t (j.val-1))) : ℕ) : ℚ) /
        (divisor R i q (n+1) : ℚ) = _
      unfold stageTotal
      rw [len]
      <;> rfl
    have h := ok.step j (by dsimp [j]; omega) (by dsimp [j]; omega) (suffix n)
    rw [idx] at h
    rw [one, add_comm]
    exact h
  have bound (n : ℕ) (hn : n ≤ 6) :
      (∑ p ∈ range (n+1), value p) + tail n ≤ value 0 + tail 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (advance n (by omega))).trans (ih (by omega))
  have nonneg : 0 ≤ tail 6 := ok.initial (suffix 6)
  exact (le_add_of_nonneg_right nonneg).trans (bound 6 le_rfl)

theorem forwardSubtotal (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (A : Fin 3 → Table)
    (ok : ∀ i, ForwardBound D gridUnit i (t.val+1) (S i t).1 (S i t).2 (A i)) :
    (∑ p ∈ range 8, subtotal D S t p) ≤
      (∑ i : Fin 3, Load.commonPrice i t * (Load.unitCap i *
        (charge D gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
          A i 7 (terminal gridUnit i (t.val+1) false)))) * 10^6 := by
  rw [subtotal_seven]
  have each (p : ℕ) (hp : p ∈ range 7) :=
    subtotalPositions D S t p ht (mem_range.mp hp)
  rw [sum_congr rfl each, ← sum_mul, sum_comm]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (forwardPrice _ _ _ _ _ _ _ (ok i)) (Load.capPos i))
    (by unfold Load.commonPrice Load.common; positivity)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

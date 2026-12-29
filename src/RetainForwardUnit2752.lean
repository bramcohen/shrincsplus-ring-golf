import RetainForward2752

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

abbrev Populations := ℕ → Paired.Duty.Numeric.Kernel → ℕ

def populationUnit (R : ℕ) (i : Fin 3) (q b : ℕ) :=
  2^192 * rollUnit (Event.width i) q (rowUnit R q) (7-b)

def scaledTable (R : ℕ) (i : Fin 3) (q : ℕ) (B : Populations) : Table :=
  fun b F => (B b F : ℚ) / (populationUnit R i q b : ℚ)

def ingress (D : Books) (i : Fin 3) (q e t : ℕ) (b : Fin 11)
    (F : Paired.Duty.Numeric.Kernel) :=
  let u := Event.width i
  let V := encodeYoung q (prescribed D u q e t (b.val-1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) F n

theorem roll_at (u q R b : ℕ) (hb : b ≤ 6) :
    rollUnit u q R (7-b) = advanceUnit u b q (rollUnit u q R (7-(b+1))) := by
  conv_lhs => rw [show 7-b = 7-(b+1)+1 by omega, rollUnit]
  rw [show 7-(7-(b+1)+1) = b by omega]

theorem populationUnit_step (R : ℕ) (i : Fin 3) (q b : ℕ) (hb : b ≤ 6) :
    populationUnit R i q b =
      advanceUnit (Event.width i) b q 1 * populationUnit R i q (b+1) := by
  unfold populationUnit
  rw [roll_at _ _ _ b hb]
  unfold advanceUnit
  ring

theorem startStep_eq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (b : Fin 11)
    (hb : b.val ≤ 6) (F : Paired.Duty.Numeric.Kernel) :
    startStep D R i q e t b F =
      (ingress D i q e t b F : ℚ) / (populationUnit R i q b.val : ℚ) := by
  simp only [startStep, ingress, populationUnit, deckUnit, if_neg (show b.val ≠ 7 by omega)]
  rw [roll_at _ _ _ b.val hb]

theorem naturalForward (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (B : Populations)
    (step : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → ∀ F,
      B b.val (ordinaryStep (Event.width i) b.val q F) + ingress D i q e t b F ≤
        advanceUnit (Event.width i) b.val q 1 * B (b.val+1) F) :
    ForwardBound D R i q e t (scaledTable R i q B) := by
  constructor
  · intro F
    unfold scaledTable
    positivity
  · intro b lo hi F
    rw [startStep_eq _ _ _ _ _ _ _ hi]
    unfold scaledTable
    rw [← add_div, ← Nat.cast_add, populationUnit_step _ _ _ b.val hi]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (step b lo hi F))
      (Nat.cast_nonneg _)) ?_
    simp only [Nat.cast_mul]
    by_cases hz : (advanceUnit (Event.width i) b.val q 1 : ℚ) = 0
    · rw [hz, zero_mul, zero_div]
      positivity
    · exact (mul_div_mul_left _ _ hz).le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

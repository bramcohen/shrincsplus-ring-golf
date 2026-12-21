import Uniform2754ChainRepairGapClipEstimate

/-! An origin window at block zero has no side loads. Its packed
polynomial is the constant one, regardless of the badge counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}

open _root_.Alias29.Radix

theorem origin_ink (fit : FitsSummary n (origin k) s) (u E L : ℕ) :
    ink u 0 E L s = 1 := by
  have hx : s.pop 1 = 0 := fit.x
  have hy : s.pop 2 = 0 := fit.y
  have hz : s.pop 3 = 0 := Nat.eq_zero_of_le_zero fit.z
  apply prod_eq_one
  intro a ha
  rw [mem_range] at ha
  have le := fit.le a
  interval_cases a
  · simp [colorFactor,rgb,rateUnit,enter]
  · simp [hx,show s.badges 1 = 0 by omega]
  · simp [hy,show s.badges 2 = 0 by omega]
  · simp [hz,show s.badges 3 = 0 by omega]
  · simp [colorFactor,rgb,num]

private theorem empty_digit (i : ℕ) : unpack 2 0 i = 0 := by
  induction i <;> simp_all [unpack]

theorem origin_packed (fit : FitsSummary n (origin k) s) (u : ℕ) (A : ℕ → ℕ → ℚ) :
    packed u 0 n s A = A 0 0 := by
  simp only [packed,origin_ink fit]
  change row n 2 1 (den u 0) A = _
  rw [row,sum_eq_single 0]
  · simp [unpack]
  · rintro (_|i) _ h
    · contradiction
    · simp [unpack,empty_digit]
  · intro h
    exact (h (mem_range.mpr (by positivity))).elim

#print axioms origin_packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

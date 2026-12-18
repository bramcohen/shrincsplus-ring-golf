import Uniform2754RimArithmeticMarginCheck
import Uniform2754RimArithmeticThree
import Uniform2754RimArithmeticDoubleCheck
import Uniform2754RimArithmeticOneCheck
import Uniform2754RimArithmeticCenterCheck
import Uniform2754RimArithmeticSmall
import Uniform2754RimArithmeticReplay
import Uniform2754RimArithmeticDefNormalize
import Uniform2754RimArithmeticEndBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- The unconditional part of the receipt comparison. -/
theorem transfer_edge_le (c h : ℕ) (hc : c+h ≤ 78) (edge : h = 0 ∨ c+h ≤ 1) :
    transfer c h ≤ limit sparseReceipt c h := by
  rcases edge with rfl | tiny
  · exact transfer_center_le c hc
  · exact transfer_small_le c h tiny

theorem numerator_low_checked (c h : ℕ) (hc : c+h ≤ 78) (low : h ≤ 2) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  have e : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact numerator_center_checked c hc
  · exact Linear.numerator_one_checked c (by omega)
  · exact Linear.numerator_two_checked c (by omega)

theorem transfer_low_le (c h : ℕ) (hc : c+h ≤ 78) (low : h ≤ 2) :
    transfer c h ≤ limit sparseReceipt c h := by
  unfold transfer
  rw [numerator_low_checked c h hc low,Int.cast_natCast]
  exact candidate78_le c h hc

/-- Entire triangle through total degree three and every column with h ≤ 2. -/
theorem numerator_checked (c h : ℕ) (hc : c+h ≤ 78) (small : h ≤ 2 ∨ c+h ≤ 3) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  by_cases low : h ≤ 2
  · exact numerator_low_checked c h hc low
  obtain ⟨rfl,rfl⟩ : c = 0 ∧ h = 3 := by omega
  exact Pool.numerator03

theorem transfer_checked_le (c h : ℕ) (hc : c+h ≤ 78) (small : h ≤ 2 ∨ c+h ≤ 3) :
    transfer c h ≤ limit sparseReceipt c h := by
  unfold transfer
  rw [numerator_checked c h hc small,Int.cast_natCast]
  exact candidate78_le c h hc

/-- Exact integer computation outstanding in the mixed part of the triangle.
This statement references neither the receipt nor the rounded endpoints. -/
def MixedReplay : Prop :=
  ∀ c h : ℕ, c+h ≤ 78 → 3 ≤ h → 4 ≤ c+h →
    Pool.replay c h = (get (lookup candidate78 c) h : ℤ)

/-- Integration lemma. Does not assert that the mixed replay has been certified. -/
theorem transfer_le_of_replay (check : MixedReplay) (c h : ℕ) (hc : c+h ≤ 78) :
    transfer c h ≤ limit sparseReceipt c h := by
  by_cases low : h ≤ 2 ∨ c+h ≤ 3
  · exact transfer_checked_le c h hc low
  have eq := check c h hc (by omega) (by omega)
  rw [Pool.replay_eq] at eq
  unfold transfer
  rw [eq,Int.cast_natCast]
  exact candidate78_le c h hc

/-- Alternative one-sided accuracy target for a rounded replay. -/
def MixedAccuracy : Prop :=
  ∀ c h : ℕ, c+h ≤ 78 → 3 ≤ h → 4 ≤ c+h →
    (Pool.replay c h : ℚ) / paddedDen 78 h ≤
      (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h + 1 / 2^58

theorem transfer_le_of_accuracy (check : MixedAccuracy) (c h : ℕ) (hc : c+h ≤ 78) :
    transfer c h ≤ limit sparseReceipt c h := by
  by_cases low : h ≤ 2 ∨ c+h ≤ 3
  · exact transfer_checked_le c h hc low
  have e := check c h hc (by omega) (by omega)
  rw [Pool.replay_eq] at e
  exact e.trans (candidate78_margin c h hc (by omega))

#print axioms transfer_le_of_accuracy
#print axioms transfer_edge_le
#print axioms transfer_low_le
#print axioms transfer_checked_le
#print axioms transfer_le_of_replay
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

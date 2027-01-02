import Uniform2754RimArithmeticThree
import Uniform2754RimArithmeticDoubleCheck
import Uniform2754RimArithmeticOneCheck
import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticScaleCenter
import Uniform2754RimArithmeticEndCenter
import Uniform2754RimArithmeticEndExact78Share2752
import Uniform2754RimArithmeticScale
import Uniform2754RimArithmeticEnd
import Uniform2754RimArithmeticReplay
import Uniform2754RimArithmeticDefNormalize
import Uniform2754RimArithmeticEndBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 16000000
set_option maxRecDepth 29000
section
theorem transfer_small_le (c h : ℕ) (small : c+h ≤ 1) :
    transfer c h ≤ limit sparseReceipt c h := by
  apply le_trans _ (endpoint_le c h (by omega))
  have p : (c = 0 ∧ h = 0) ∨ (c = 0 ∧ h = 1) ∨ (c = 1 ∧ h = 0) := by omega
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [transfer_small.1]
    decide +kernel
  · rw [transfer_small.2.1]
    decide +kernel
  · rw [transfer_small.2.2]
    decide +kernel

#print axioms transfer_small_le
end

section
def checkedGuard (c : ℕ) : ℤ := centerValues[c]?.getD 0
def columnEntry (c : ℕ) : ℤ := get (lookup candidate78 c) 0

theorem columnChecked : columnTest centerPacked checkedGuard columnEntry = true := by
  decide +kernel

theorem numerator_center_checked (c : ℕ) (hc : c ≤ 78) :
    numerator c 0 = (get (lookup candidate78 c) 0 : ℤ) :=
  column_sound centerPacked checkedGuard columnEntry centerPacked_eq
    (fun i hi => (centerGuard_eq i hi).symm) columnChecked c hc

theorem transfer_center_le (c : ℕ) (hc : c ≤ 78) :
    transfer c 0 ≤ limit sparseReceipt c 0 := by
  unfold transfer
  rw [numerator_center_checked c hc, Int.cast_natCast]
  exact candidate78_le c 0 hc

#print axioms columnChecked
#print axioms transfer_center_le
end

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

#print axioms transfer_edge_le
#print axioms transfer_low_le
#print axioms transfer_checked_le
#print axioms transfer_le_of_replay
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

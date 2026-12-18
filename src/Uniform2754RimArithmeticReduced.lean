import Uniform2754EnvelopeRemaining
import Uniform2754RimArithmeticReducedE00C1H3
import Uniform2754RimArithmeticReducedE00C0H4
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

theorem numerator_four (c h : ℕ) (small : c+h ≤ 4) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  by_cases e : h ≤ 2 ∨ c+h ≤ 3
  · exact numerator_checked c h (by omega) e
  have t : c = 0 ∧ h = 4 ∨ c = 1 ∧ h = 3 := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Reduced.E00C0H4
  · exact Reduced.E00C1H3

theorem transfer_four (c h : ℕ) (small : c+h ≤ 4) :
    transfer c h ≤ limit sparseReceipt c h := by
  unfold transfer
  rw [numerator_four c h small,Int.cast_natCast]
  exact candidate78_le c h (by omega)

theorem enoughD2_after_four
    (b : ∀ c h, (c,h) ∈ remaining 28 → 5 ≤ c+h →
      numerator c h = (get (lookup candidate78 c) h : ℤ))
    (c h : ℕ) (a : c < 6) (e : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  apply enoughD2 _ c h a e
  intro i j hij
  by_cases sm : i+j ≤ 4
  · exact numerator_four i j sm
  · exact b i j hij (by omega)

theorem enoughD1_after_four
    (b : ∀ c h, (c,h) ∈ remaining 34 → 5 ≤ c+h →
      transfer c h ≤ limit sparseReceipt c h) : MixedUpper := by
  apply enoughD1
  intro i j hij
  by_cases sm : i+j ≤ 4
  · exact transfer_four i j sm
  · exact b i j hij (by omega)

#print axioms numerator_four
#print axioms enoughD2_after_four
#print axioms enoughD1_after_four
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

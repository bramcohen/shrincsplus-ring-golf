import Uniform2754EnvelopeRemaining
import Uniform2754RimArithmeticReducedE00C1H3
import Uniform2754RimArithmeticReducedE00C0H4
import Uniform2754RimArithmeticReducedTotalsEarly0
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
section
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

theorem numerator_h3 (c : ℕ) (hc : c < 6) :
    numerator c 3 = (get (lookup candidate78 c) 3 : ℤ) := by
  by_cases sm : c ≤ 1
  · exact numerator_four c 3 (by omega)
  have e : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact Reduced.StripeEarly0c2
  · exact Reduced.StripeEarly0c3
  · exact Reduced.StripeEarly0c4
  · exact Reduced.StripeEarly0c5

theorem numerator_reduced (c h : ℕ) (hc : c+h ≤ 78)
    (sm : h ≤ 2 ∨ c+h ≤ 4 ∨ (h = 3 ∧ c < 6)) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  rcases sm with a|a|⟨rfl,a⟩
  · exact numerator_low_checked c h hc a
  · exact numerator_four c h a
  · exact numerator_h3 c a

theorem transfer_reduced (c h : ℕ) (hc : c+h ≤ 78)
    (sm : h ≤ 2 ∨ c+h ≤ 4 ∨ (h = 3 ∧ c < 6)) :
    transfer c h ≤ limit sparseReceipt c h := by
  unfold transfer
  rw [numerator_reduced c h hc sm,Int.cast_natCast]
  exact candidate78_le c h hc

def leftToCheck (n : ℕ) := (remaining n).filter (fun z => 4 ≤ z.2 ∧ 5 ≤ z.1+z.2)

theorem left_card : (leftToCheck 28).card = 134 ∧ (leftToCheck 34).card = 170 := by
  decide +kernel

theorem fillD2
    (b : ∀ c h, (c,h) ∈ leftToCheck 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ))
    (c h : ℕ) (a : c < 6) (e : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  apply enoughD2_after_four _ c h a e
  intro i j hij high
  have hi : i < 6 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
  have hj : 3 ≤ j := (Finset.mem_filter.mp hij).2.1
  by_cases low : j = 3
  · subst j; exact numerator_h3 i hi
  exact b i j (Finset.mem_filter.mpr ⟨hij,show 4 ≤ j by omega,high⟩)

theorem fillD1
    (b : ∀ c h, (c,h) ∈ leftToCheck 34 →
      transfer c h ≤ limit sparseReceipt c h) : MixedUpper := by
  apply enoughD1_after_four
  intro i j hij high
  have hi : i < 6 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
  have hj : 3 ≤ j := (Finset.mem_filter.mp hij).2.1
  by_cases low : j = 3
  · exact transfer_reduced i j (by omega) (by omega)
  exact b i j (Finset.mem_filter.mpr ⟨hij,show 4 ≤ j by omega,high⟩)

#print axioms numerator_reduced
#print axioms transfer_reduced
#print axioms fillD1
#print axioms fillD2
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

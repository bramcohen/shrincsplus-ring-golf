import Uniform2754Envelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 1000

def remaining (n : ℕ) := ((Finset.range 6).product (Finset.range 35)).filter
  (fun z => 3 ≤ z.2 ∧ 4 ≤ z.1+z.2 ∧ z.1+z.2 ≤ n)

theorem stillNeeded : (remaining 34).card = 176 ∧ (remaining 28).card = 140 := by
  decide +kernel

theorem inside (c h n : ℕ) (a : c < 6) (e : c+h ≤ n) (b : n ≤ 34)
    (s : ¬(h ≤ 2 ∨ c+h ≤ 3)) : (c,h) ∈ remaining n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr a,Finset.mem_range.mpr (show h < 35 by omega)⟩,?_⟩
  exact ⟨show 3 ≤ h by omega,show 4 ≤ c+h by omega,e⟩

theorem enoughD1 (bounds : ∀ c h, (c,h) ∈ remaining 34 →
    transfer c h ≤ limit sparseReceipt c h) : MixedUpper := by
  intro c h mem
  have a : c < 6 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp mem).1).1
  have k : c+h < 35 := (Finset.mem_filter.mp mem).2.2.2
  have result : transfer c h ≤ limit sparseReceipt c h := by
    by_cases sm : h ≤ 2 ∨ c+h ≤ 3
    · exact transfer_checked_le c h (by omega) sm
    exact bounds c h (inside c h 34 (by omega) (by omega) le_rfl sm)
  unfold transfer limit at result
  rw [div_le_div_iff₀ (by exact_mod_cast denominator_pos h) (by positivity)] at result
  rw [Pool.replay_eq]
  exact_mod_cast result

theorem enoughD2 (bounds : ∀ c h, (c,h) ∈ remaining 28 →
    numerator c h = (get (lookup candidate78 c) h : ℤ))
    (c h : ℕ) (a : c < 6) (e : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  by_cases sm : h ≤ 2 ∨ c+h ≤ 3
  · exact numerator_checked c h (by omega) sm
  exact bounds c h (inside c h 28 a e (by decide) sm)

#print axioms stillNeeded
#print axioms enoughD1
#print axioms enoughD2
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

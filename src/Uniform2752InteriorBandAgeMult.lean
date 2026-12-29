import Uniform2752InteriorBandAgeHist
import Uniform2752InteriorBandAgeSort
import Uniform2752InteriorBandWordCount

/-! One short bin pays for every ordering of the erased ages.
The bin may contain only a subset of all possible words. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem paid_orders {n : ℕ} (F : Finset (Fin n → Fin 3)) (l : List ℕ)
    (same : ∀ g ∈ F, List.Perm (ageList g) l) :
    ∑ g ∈ F, ∏ i, units (g i) ≤ (mult l : ℚ) := by
  rcases F.eq_empty_or_nonempty with h|⟨g,hg⟩
  · rw [h,sum_empty]
    positivity
  have common (k : Fin n → Fin 3) (hk : k ∈ F) := (same k hk).trans (same g hg).symm
  have bound := word_count F (fun a => Fintype.card {i // g i = a}) (by
    intro k hk a
    rw [← count_age k a,← count_age g a]
    exact (common k hk).count_eq _)
  rw [← mult_perm (same g hg),mult,denom_age,ageList,List.length_ofFn,fact_eq]
  calc
    _ = ∑ _k ∈ F, (ageWeight (ageList g) : ℚ) :=
      sum_congr rfl fun k hk => weight_of_perm (common k hk)
    _ = (F.card : ℚ) * ageWeight (ageList g) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (Nat.cast_nonneg _)

#print axioms paid_orders
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

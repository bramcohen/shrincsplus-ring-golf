import Uniform2752InteriorBandInitialSet

/-! Summing over actual center subsets gives the entry vector
used by the rational fold, including counts above q. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Boundary
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Λ A : Type} [Fintype Λ] [Fintype A]

theorem count_centers (t : A) (c : ℕ) :
    (univ.filter fun x : Λ → A => (centerSet t x).card = c).card =
      binomial (Fintype.card A) (Fintype.card Λ) c := by
  let S := univ.filter fun x : Λ → A => (centerSet t x).card = c
  let T := powersetCard c (univ : Finset Λ)
  have mem : ∀ x ∈ S, centerSet t x ∈ T :=
    fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  have eq (s : Finset Λ) (hs : s ∈ T) :
      (S.filter fun x => centerSet t x = s).card =
        (Fintype.card A - 1) ^ (Fintype.card Λ - c) := by
    have size := (mem_powersetCard.mp hs).2
    rw [← size,← fixed_centers t s]
    apply congrArg Finset.card
    ext x
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨by rw [e,size],e⟩⟩
  calc
    S.card = ∑ x ∈ S, 1 := by simp
    _ = ∑ s ∈ T, (S.filter fun x => centerSet t x = s).card := by
      rw [← sum_fiberwise_of_maps_to mem]
      simp
    _ = ∑ _s ∈ T, (Fintype.card A - 1) ^ (Fintype.card Λ - c) := sum_congr rfl eq
    _ = _ := by simp [T,binomial,card_powersetCard]

#print axioms count_centers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Boundary

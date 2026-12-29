import Uniform2752InteriorBandMaskSum
import Uniform2752InteriorBandInclusion

/-! Exact agreement of the tariff numerator with the mass of
words visiting every site in an indexed set. Equal weights need
not represent the same site. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem onto_mass {X : Type} (w : X → ℕ) (d n : ℕ) (x : ℕ → X)
    (inj : Set.InjOn x ↑(range n)) :
    (onto ((List.range n).map (w ∘ x)) d).toNat = mass w d ((range n).image x) := by
  have subsets : Set.InjOn (fun A : Finset ℕ => A.image x) ↑(range n).powerset := by
    intro A hA B hB eq
    change A.image x = B.image x at eq
    have subA := mem_powerset.mp hA
    have subB := mem_powerset.mp hB
    ext i
    constructor
    · intro hi
      have h : x i ∈ B.image x := by rw [← eq]; exact mem_image_of_mem x hi
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      exact inj (subB hj) (subA hi) e ▸ hj
    intro hi
    have h : x i ∈ A.image x := by rw [eq]; exact mem_image_of_mem x hi
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    exact inj (subA hj) (subB hi) e ▸ hj
  have all : (range n).powerset.image (fun A => A.image x) = ((range n).image x).powerset := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun A h =>
      mem_powerset.mpr (image_mono x (mem_powerset.mp h))) ?_
    rw [card_image_of_injOn subsets,card_powerset,card_powerset,card_image_of_injOn inj]
  suffices h : onto ((List.range n).map (w ∘ x)) d = (mass w d ((range n).image x) : ℤ) by
    rw [h,Int.toNat_natCast]
  rw [by_mask,inclusion,← all,sum_image subsets,card_image_of_injOn inj,card_range]
  refine sum_congr rfl fun A ha => ?_
  have small := inj.mono (show A ⊆ range n from mem_powerset.mp ha)
  rw [card_image_of_injOn small,sum_image small]
  rfl

#print axioms onto_mass
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words

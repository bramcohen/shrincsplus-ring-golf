import Uniform2752InteriorBandEnds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! Count the labels initially at the target. Fixing the actual
center subset leaves one independent noncenter choice per
remaining label, uniformly in the target position. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Boundary
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Λ A : Type} [Fintype Λ] [Fintype A]

def centerSet (t : A) (x : Λ → A) := univ.filter fun l => x l = t

theorem fixed_centers (t : A) (S : Finset Λ) :
    (univ.filter fun x : Λ → A => centerSet t x = S).card =
      (Fintype.card A - 1) ^ (Fintype.card Λ - S.card) := by
  let opts (l : Λ) := if l ∈ S then ({t} : Finset A) else univ.erase t
  have eq : (univ.filter fun x : Λ → A => centerSet t x = S) = Fintype.piFinset opts := by
    ext x
    rw [mem_filter,Fintype.mem_piFinset]
    constructor
    · rintro ⟨_,eq⟩ l
      by_cases e : x l = t <;> simp [opts,← eq,centerSet,e]
    intro h
    refine ⟨mem_univ _,?_⟩
    ext l
    have hh := h l
    by_cases e : l ∈ S <;> simp [opts,e,centerSet] at hh ⊢ <;> exact hh
  rw [eq,Fintype.card_piFinset]
  have count (l : Λ) : (opts l).card = if l ∉ S then Fintype.card A - 1 else 1 := by
    by_cases e : l ∈ S <;> simp [opts,e,card_erase_of_mem]
  simp_rw [count]
  rw [← prod_filter,prod_const,show univ.filter (fun l => l ∉ S) = univ \ S by ext; simp,
    card_sdiff_of_subset (subset_univ S),card_univ]

#print axioms fixed_centers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Boundary

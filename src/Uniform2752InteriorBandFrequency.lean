import Mathlib

/-! Site multiplicities agree with the counts in an indexed list. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
open scoped Classical
set_option autoImplicit false

theorem frequency {X : Type} (w : X → ℕ) (n : ℕ) (x : ℕ → X)
    (inj : Set.InjOn x ↑(range n)) (b : ℕ) :
    ((List.range n).map (w ∘ x)).count b =
      (((range n).image x).filter (fun y => w y = b)).card := by
  rw [List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range]
  let F := (range n).filter fun i => w (x i) = b
  have eq : F.image x = ((range n).image x).filter (fun y => w y = b) := by
    ext y
    simp only [F,mem_image,mem_filter]
    constructor
    · rintro ⟨i,⟨hi,e⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,e⟩
    rintro ⟨⟨i,hi,rfl⟩,e⟩
    exact ⟨i,⟨hi,e⟩,rfl⟩
  have sub : F ⊆ range n := filter_subset _ _
  rw [← eq,card_image_of_injOn (inj.mono sub)]
  simp [F]

#print axioms frequency
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words

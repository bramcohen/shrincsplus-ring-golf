import Uniform2752InteriorBandDelRest

/-! The reference traversal records the same erased ages as a
labelled physical deletion, up to order. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def ageList {n : ℕ} (g : Fin n → Fin 3) := List.ofFn fun i => 3 + (g i).val

theorem age_order {n : ℕ} {R : Finset Arc} {p : Pick n} (h : Deletes R p)
    (valid : p.1 ⊆ arcs) :
    List.Perm (ages p.1 (univ.image p.2)) (ageList (code p).1) := by
  have sub : univ.image p.2 ⊆ p.1 := image_subset_iff.mpr fun i _ => h.sub i
  have inside : ∀ x ∈ univ.image p.2, interior x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.inside i
  have inj : Function.Injective (fun i => index (p.2 i)) := fun i j e =>
    h.inj (inject (valid (h.sub i)) (valid (h.sub j)) e)
  have perm : List.Perm (chosen p.1 (univ.image p.2)) (List.ofFn fun i => index (p.2 i)) := by
    apply (List.perm_ext_iff_of_nodup (chosen_nd valid _) (List.nodup_ofFn.mpr inj)).mpr
    intro j
    rw [← List.mem_toFinset,chosen_mem valid sub inside,image_image]
    simp [List.mem_ofFn,Function.comp_def]
  refine (perm.map Uniform2752InteriorBandSieveRef.age).trans ?_
  rw [List.map_ofFn,ageList]
  apply List.Perm.of_eq
  congr 1
  funext i
  have hi := (h.inside i).1
  simp only [Function.comp_apply,Uniform2752InteriorBandSieveRef.age,
    at_index (valid (h.sub i)),record,code,age]
  omega

#print axioms age_order
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

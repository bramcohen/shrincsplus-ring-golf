import Uniform2752InteriorBandChainsRef
import Uniform2752InteriorBandEraseBound

/-! Any subset of the eligible physical arcs can be selected
by the reference deletion traversal. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (subs canDel)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem filter_subs (p : ℕ → Bool) (xs : List ℕ) : xs.filter p ∈ subs xs := by
  induction xs with
  | nil => simp [subs]
  | cons x xs ih =>
    rw [List.filter_cons,subs]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append_left _ ih

theorem eligible {x : Arc} (hx : x ∈ arcs) (inside : interior x) (p : List ℕ)
    (hp : index x ∈ p) : index x ∈ canDel p := by
  obtain ⟨l,r,_⟩ := Profile.edge x hx
  have hl : 0 < lo x := Nat.pos_of_ne_zero (mt l.mpr inside.2.1.ne')
  have hr : hi x < 128 := lt_of_le_of_ne (limits x hx).2 (mt r.mpr inside.2.2.ne)
  refine List.mem_filter.mpr ⟨hp,?_⟩
  simp only [Uniform2752InteriorBandSieveRef.lo,Uniform2752InteriorBandSieveRef.hi,
    Uniform2752InteriorBandSieveRef.age,Uniform2752InteriorBandSieveRef.width,
    at_index hx,record,hl,hr,inside.1,decide_true,Bool.and_self]

def chosen (S E : Finset Arc) := (canDel (encoded S)).filter (fun j => decide (j ∈ E.image index))

theorem chosen_mem {S E : Finset Arc} (valid : S ⊆ arcs) (sub : E ⊆ S)
    (inside : ∀ x ∈ E, interior x) : (chosen S E).toFinset = E.image index := by
  ext j
  rw [List.mem_toFinset,chosen,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact eligible (valid (sub hx)) (inside x hx) _
    (List.mem_map.mpr ⟨x,mem_ordered.mpr (sub hx),rfl⟩)

#print axioms chosen_mem
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

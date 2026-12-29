import Uniform2752InteriorBandDelRef

/-! The reference remnant determines the physical remnant,
without relying on any order chosen for the deleted sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (deleteRef sortNat mult)
open scoped Classical
noncomputable section
set_option autoImplicit false

def rest (S E : Finset Arc) := (encoded S).filter fun j => !(chosen S E).contains j
def ages (S E : Finset Arc) := (chosen S E).map Uniform2752InteriorBandSieveRef.age

theorem deleted (S E : Finset Arc) :
    (rest S E,sortNat (ages S E),mult (ages S E)) ∈ deleteRef (encoded S) :=
  List.mem_map.mpr ⟨chosen S E,filter_subs _ _,rfl⟩

theorem encoded_set (S : Finset Arc) : (encoded S).toFinset = S.image index := by
  ext j
  simp [encoded,mem_ordered]

theorem encoded_nd {S : Finset Arc} (valid : S ⊆ arcs) : (encoded S).Nodup := by
  have nd : (ordered S).Nodup := (List.mergeSort_perm _ _).symm.nodup S.nodup_toList
  exact List.Nodup.map_on (fun _ ha _ hb e =>
    inject (valid (mem_ordered.mp ha)) (valid (mem_ordered.mp hb)) e) nd

theorem chosen_nd {S : Finset Arc} (valid : S ⊆ arcs) (E : Finset Arc) :
    (chosen S E).Nodup := ((encoded_nd valid).filter _).filter _

theorem rest_set {S E : Finset Arc} (valid : S ⊆ arcs) (sub : E ⊆ S)
    (inside : ∀ x ∈ E, interior x) : (rest S E).toFinset = (S \ E).image index := by
  have dis (x : Arc) (hx : x ∈ S) : index x ∈ E.image index ↔ x ∈ E := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      rwa [← inject (valid (sub hy)) (valid hx) e]
    exact fun h => mem_image_of_mem _ h
  ext j
  rw [List.mem_toFinset,rest,List.mem_filter,← List.mem_toFinset,encoded_set]
  have eq : ((chosen S E).contains j = true) ↔ j ∈ E.image index := by
    rw [← chosen_mem valid sub inside,List.mem_toFinset,List.contains_iff_mem]
  have no : (!(chosen S E).contains j) = true ↔ j ∉ E.image index := by rw [← eq]; simp
  rw [no]
  constructor
  · rintro ⟨m,no⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,mt (dis x hx).mpr no⟩,rfl⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  exact ⟨mem_image_of_mem _ a,mt (dis x a).mp b⟩

#print axioms rest_set
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

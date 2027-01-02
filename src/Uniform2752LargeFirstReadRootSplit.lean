import Uniform2752LargeFirstReadRootTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X I : Type} [DecidableEq I] [Fintype I]

theorem isolate_first (is : List (Unit ⊕ I)) (nd : is.Nodup) (all : is.toFinset = univ)
    (v : Root X) (u : I → Root X) :
    ∃ left right : List (Root X),
      (is.map (rootAt v u)).reverse = left ++ v :: right ∧
      (∀ z ∈ left ++ right, ∃ i, z = u i) ∧
      (∀ f : Root X → ℚ, ((left ++ right).map f).prod = ∏ i, f (u i)) ∧
      (∀ f : Root X → ℚ, ((left ++ right).map f).sum = ∑ i, f (u i)) := by
  have each (i) : i ∈ is.reverse :=
    List.mem_reverse.mpr (List.mem_toFinset.mp (all.symm ▸ mem_univ i))
  obtain ⟨l,r,eq⟩ := List.append_of_mem (each (.inl ()))
  have rev : is.reverse.Nodup := List.nodup_reverse.mpr nd
  rw [eq,List.nodup_append,List.nodup_cons] at rev
  have no : Sum.inl () ∉ l ++ r := by
    intro mem
    rcases List.mem_append.mp mem with h|h
    · exact rev.2.2 _ h _ (List.mem_cons_self ..) rfl
    exact rev.2.1.1 h
  have unique : (l ++ r).Nodup := List.nodup_append.mpr
    ⟨rev.1,rev.2.1.2,fun _ h _ k => rev.2.2 _ h _ (List.mem_cons_of_mem _ k)⟩
  have image : (l ++ r).toFinset = univ.image (Sum.inr : I → Unit ⊕ I) := by
    ext i
    cases i with
    | inl a => cases a; simpa using no
    | inr i =>
      have h := each (.inr i)
      rw [eq] at h
      simpa using h
  refine ⟨l.map (rootAt v u), r.map (rootAt v u),?_,?_,?_,?_⟩
  · rw [← List.map_reverse,eq,List.map_append,List.map_cons]; rfl
  · intro z hz
    rw [← List.map_append] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    cases a with
    | inl x => cases x; exact (no ha).elim
    | inr i => exact ⟨i,rfl⟩
  · intro f
    rw [← List.map_append,List.map_map,← List.prod_toFinset _ unique,image,
      prod_image (Function.Injective.injOn Sum.inr_injective)]
    rfl
  · intro f
    rw [← List.map_append,List.map_map,← List.sum_toFinset _ unique,image,
      sum_image (Function.Injective.injOn Sum.inr_injective)]
    rfl

#print axioms isolate_first
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

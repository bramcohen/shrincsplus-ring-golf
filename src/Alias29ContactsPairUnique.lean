import Alias29ContactsPairTags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
variable {H : Type} {u b : ℕ} {f : Fin 4 → Bool} {g : H → Status} {m : Mask}

theorem plainSmall (r : Run) : (Choice.plain r).radius ≠ 4 := by
  simp [Choice.radius];split <;> decide

theorem outerOnly {s : Status} {l : Role} {r : Choice} (h : r ∈ offers s u b f l)
    (t : r.radius=4) :
    ∃ i, l=some (i,true) ∧ r.shape.finalBit-1=i.val := by
  cases l with
  | none =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact False.elim (plainSmall a t)
  | some x =>
    rcases x with ⟨i,o⟩
    rw [offers] at h;split at h
    · contradiction
    cases o
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      split at t
      · simp [Choice.radius] at t
      exact False.elim (plainSmall a t)
    simp [Choice.reserved] at h
    rcases h with rfl|rfl <;> exact ⟨i,rfl,by simp [Choice.shape,Run.finalBit]⟩

theorem forcedOuter {s : Status} {i : Fin 4} {r : Choice}
    (h : r ∈ offers s u b f (some (i,true))) : r.radius=4 := by
  rw [offers] at h;split at h
  · contradiction
  simp [Choice.reserved] at h
  rcases h with rfl|rfl <;> rfl

variable {a : Labeling m H} (x : Choices g u b f (role a))

theorem actualFour : has (picked x) 4 ↔ m.Nonempty := by
  constructor
  · rintro ⟨j,t⟩
    have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
    obtain ⟨i,h,_⟩ := outerOnly q t
    rw [role] at h;split at h
    · rename_i h0;exact ⟨_,h0.choose.1.property⟩
    contradiction
  rintro ⟨i,h⟩
  let j := a (⟨i,h⟩,true)
  refine ⟨j,?_⟩
  have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  rw [show role a j = some (i,true) from roleAt a (⟨i,h⟩,true)] at q
  exact forcedOuter q

theorem locateFour (j : H) (t : (picked x j).radius=4) :
    ∃ i : ↥m, j = a (i,true) ∧ edge (picked x) j=i.val.val := by
  have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  obtain ⟨i,h,p⟩ := outerOnly q t
  rw [role] at h;split at h
  · rename_i hy
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨hy.choose.1,by rw [←h.2];exact hy.choose_spec.symm,by rw [h.1];exact p⟩
  contradiction

theorem onlyFour (j k : H) (e : four (picked x) j) (t : four (picked x) k) : j=k := by
  obtain ⟨i,rfl,p⟩ := locateFour x j e.1
  obtain ⟨l,rfl,q⟩ := locateFour x k t.1
  have h := e.2 _ t.1
  have v := t.2 _ e.1
  have : i=l := Subtype.ext (Fin.ext (by omega))
  rw [this]
#print axioms onlyFour
#print axioms actualFour
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

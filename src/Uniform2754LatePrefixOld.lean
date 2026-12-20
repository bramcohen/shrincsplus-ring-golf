import Uniform2754LatePrefixRegistry

/-! Group tests mark all current survivors. Existing anonymous lanes
are appended once and become named for the rest of the block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type} [DecidableEq I] {K : Finset I} {μ : I → ℕ} {m : Marks}

def groupMask (K : Finset I) (μ : I → ℕ) (u : ℕ) (i : I) :=
  if i ∈ K then μ i ||| 2^u else μ i

theorem Registry.old (h : Registry K μ m) (small : K.card ≤ 3) (u : ℕ) :
    Registry K (groupMask K μ u) (m.update K.card (2^u) .old) := by
  obtain ⟨a,r,h⟩ := h
  let l := (K \ a.toFinset).toList
  have mem (i : I) : i ∈ l ↔ i ∈ K ∧ i ∉ a := by simp [l]
  have all (i : I) : i ∈ a ++ l ↔ i ∈ K := by
    rw [List.mem_append,mem]
    by_cases e : i ∈ a
    · simp [e,h.inside i e]
    · simp [e]
  have len : l.length = K.card - a.length := by
    have sub : a.toFinset ⊆ K := fun i hi => h.inside i (List.mem_toFinset.mp hi)
    unfold l
    rw [Finset.length_toList,card_sdiff_of_subset sub,
      List.toFinset_card_of_nodup h.distinct]
  have added : l.map (groupMask K μ u) = List.replicate l.length (2^u) := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map _,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨inside,absent⟩ := (mem i).mp hi
    have zero := h.absent i absent (fun hr => h.outside i hr inside)
    simp [groupMask,inside,zero]
  have left : a.map (groupMask K μ u) = (a.map μ).map (· ||| 2^u) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [groupMask,h.inside i hi]
  have right : r.map (groupMask K μ u) = r.map μ := by
    apply List.map_congr_left
    intro i hi
    simp [groupMask,h.outside i hi]
  refine ⟨a ++ l,r,?_,?_,?_,h.retired,fun i => (all i).mp,h.outside,?_,?_⟩
  · simp only [Marks.update,if_neg (not_lt.mpr small),h.left,List.length_map,
      List.map_append,left,added,len]
  · simp only [Marks.update,if_neg (not_lt.mpr small),h.right,right]
  · rw [List.nodup_append]
    exact ⟨h.distinct,Finset.nodup_toList _,fun i hi j hj e => ((mem j).mp hj).2 (e ▸ hi)⟩
  · intro i no nr
    have off := mt (all i).mpr no
    simp [groupMask,off,h.absent i (fun e => off (h.inside i e)) nr]
  · intro i hi
    by_cases e : i ∈ K
    · intro z
      have test := congrArg (fun v : ℕ => v.testBit u) z
      simp [groupMask,e] at test
    · rw [groupMask,if_neg e]
      exact h.marked i (List.mem_append.mpr (.inr ((List.mem_append.mp hi).resolve_left
        (mt (all i).mp e))))

#print axioms Registry.old
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

import Uniform2754ChainLateProofDpLabels

/-! Repeated date masks from padding are the unnamed surviving lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} (m : I → ℕ) {S T : Finset I}

theorem mask_perm (S : Finset I) : (maskList m S).Perm (S.toList.map m) :=
  ordered_perm _

theorem mask_const {v : ℕ} (h : ∀ i ∈ S, m i = v) :
    (maskList m S).Perm (List.replicate S.card v) := by
  refine (mask_perm m S).trans ?_
  have e : S.toList.map m = S.toList.map (fun _ => v) :=
    List.map_congr_left (fun i a => h i (mem_toList.mp a))
  rw [e,List.map_const',length_toList]

theorem mask_map (f : ℕ → ℕ) (g : I → ℕ) (h : ∀ i ∈ S, f (m i) = g i) :
    ((maskList m S).map f).Perm (maskList g S) := by
  refine ((mask_perm m S).map f).trans ?_
  rw [List.map_map,List.map_congr_left (f:=f ∘ m) (g:=g) (fun i a => h i (mem_toList.mp a))]
  exact (mask_perm g S).symm

variable [DecidableEq I]

theorem mask_union (h : Disjoint S T) :
    (maskList m S ++ maskList m T).Perm (maskList m (S ∪ T)) := by
  have n : (S.toList ++ T.toList).Nodup := by
    refine List.nodup_append.mpr ⟨S.nodup_toList,T.nodup_toList,?_⟩
    rintro i hi q hq rfl
    exact disjoint_left.mp h (mem_toList.mp hi) (mem_toList.mp hq)
  have p := (List.toFinset_toList n).symm
  rw [List.toFinset_append,toList_toFinset,toList_toFinset] at p
  refine ((mask_perm m S).append (mask_perm m T)).trans ?_
  rw [←List.map_append]
  exact (p.map m).trans (mask_perm _ _).symm

theorem mask_padded (g : I → ℕ) (v : ℕ) (sub : S ⊆ T)
    (old : ∀ i ∈ S, m i ||| v = g i) (new : ∀ i ∈ T \ S, g i = v) :
    (stepMasks v 2 T.card (maskList m S) []).1.Perm (maskList g T) := by
  have dis : Disjoint S (T \ S) := by
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have p := mask_union g dis
  rw [union_sdiff_of_subset sub] at p
  simp only [stepMasks,List.length_map,mask_length,←card_sdiff_of_subset sub]
  exact ((mask_map m (fun u => u ||| v) g old).append (mask_const g new).symm).trans p

theorem mask_fresh {i : I} (out : i ∉ S) :
    (m i :: maskList m S).Perm (maskList m (insert i S)) := by
  have h := mask_union m (show Disjoint {i} S by simpa using out)
  rw [singleton_union] at h
  have p := mask_perm m {i}
  simp only [toList_singleton,List.map_singleton] at p
  exact (p.symm.append (.refl _)).trans h

#print axioms mask_padded
#print axioms mask_fresh
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp

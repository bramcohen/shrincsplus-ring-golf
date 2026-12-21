import Uniform2754ChainLateProofDpSort
import Uniform2754ChainLateProofMaskSplits

/-! Enumerate lanes in mask order without merging equal masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} (m : I → ℕ) (S : Finset I)

noncomputable def lanes := S.toList.mergeSort fun a b => m a ≤ m b

noncomputable def maskList := ordered (S.toList.map m)

theorem lanes_perm : (lanes m S).Perm S.toList := List.mergeSort_perm _ _

theorem lanes_distinct : (lanes m S).Nodup := (lanes_perm m S).symm.nodup S.nodup_toList

theorem lanes_set [DecidableEq I] : (lanes m S).toFinset = S := by
  ext i
  rw [List.mem_toFinset,(lanes_perm m S).mem_iff,mem_toList]

theorem lanes_map : (lanes m S).map m = maskList m S :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

theorem mask_length : (maskList m S).length = S.card := by
  rw [maskList,(ordered_perm _).length_eq,List.length_map,length_toList]

theorem mask_filter (P : I → Prop) [DecidablePred P] :
    (((lanes m S).filter (fun i => P i)).map m).Perm (maskList m (S.filter P)) := by
  refine List.Perm.trans (List.Perm.map m ?_) (ordered_perm _).symm
  rw [List.perm_ext_iff_of_nodup ((lanes_distinct m S).filter _) (nodup_toList _)]
  intro i
  simp only [List.mem_filter,(lanes_perm m S).mem_iff,mem_toList,mem_filter,decide_eq_true_eq]

theorem mask_partition [DecidableEq I] (T : Finset I) :
    let q := partitionMasks m (lanes m S) (T ∩ (lanes m S).toFinset)
    q.1.Perm (maskList m (S ∩ T)) ∧ q.2.Perm (maskList m (S \ T)) := by
  have a : S.filter (fun i => i ∈ T ∩ (lanes m S).toFinset) = S ∩ T := by
    ext; simp [lanes_set]; tauto
  have b : S.filter (fun i => i ∉ T ∩ (lanes m S).toFinset) = S \ T := by
    ext; simp [lanes_set]; tauto
  rw [←a,←b]
  exact ⟨mask_filter m S _,mask_filter m S _⟩

#print axioms lanes_map
#print axioms mask_partition
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp

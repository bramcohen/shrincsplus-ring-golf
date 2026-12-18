import Uniform2754ChainPrefixProofPile
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b : ℕ} {g : Fin n → Status}

theorem divide (s t : Finset (Fin n)) (h : t ⊆ s) :
    s.toList.Perm (t.toList ++ (s \ t).toList) := by
  refine (List.perm_ext_iff_of_nodup s.nodup_toList
    (List.nodup_append'.mpr ⟨t.nodup_toList, nodup_toList _,?_⟩)).mpr ?_
  · intro i hi hi'
    exact (mem_sdiff.mp (mem_toList.mp hi')).2 (mem_toList.mp hi)
  · intro i
    simp only [mem_toList,List.mem_append,mem_sdiff]
    by_cases e : i ∈ t
    · exact iff_of_true (h e) (.inl e)
    simp [e]

def young (b : ℕ) (g : Fin n → Status) := atAge b g 0 ∪ atAge b g 1
def older (b : ℕ) (g : Fin n → Status) := (univ \ young b g) \ atAge b g 2

structure Pieces (b : ℕ) (g : Fin n → Status) (w : Window) (Z R : Finset (Fin n)) : Prop where
  order : (List.finRange n).Perm ((young b g).toList ++ ((atAge b g 2).toList ++ (Z.toList ++ R.toList)))
  youngCount : (young b g).card = w.k + w.x
  zCount : Z.card = w.z
  restCount : R.card = n-w.k-w.x-w.y-w.z
  zAge : ∀ i ∈ Z, ageAt b (g i) = 3 ∨ ageAt b (g i) = 4
  oldAge : ∀ i ∈ R, ageAt b (g i) = 4

theorem splitWindow {w : Window} (h : Describes b g w) :
    ∃ Z R, Pieces b g w Z R := by
  have y : (young b g).card = w.k+w.x := by
    rw [young,card_union_of_disjoint,h.k,h.x]
    exact disjoint_left.mpr (fun i x y => by
      have a : ageAt b (g i)=0 := (mem_filter.mp x).2
      have c : ageAt b (g i)=1 := (mem_filter.mp y).2
      omega)
  have sub : atAge b g 2 ⊆ univ \ young b g := by
    intro i
    simp [atAge,young];omega
  have o (i : Fin n) : i ∈ older b g ↔ 3 ≤ ageAt b (g i) := by
    simp [older,young,atAge];omega
  have cnt : (older b g).card = n-(w.k+w.x)-w.y := by
    rw [older,card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,y,h.y]
  have part : atAge b g 3 ⊆ older b g := fun i hi =>
    (o i).mpr (le_of_eq (mem_filter.mp hi).2.symm)
  have size := h.size
  rw [Fintype.card_fin] at size
  have capacity : w.z ≤ (older b g).card := by omega
  obtain ⟨Z,lo,hi,eq⟩ := Finset.exists_subsuperset_card_eq part h.z capacity
  refine ⟨Z,older b g \ Z,⟨?_,y,eq,?_,?_,?_⟩⟩
  · have p : (univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [←List.toFinset_finRange];exact List.toFinset_toList (List.nodup_finRange _)
    exact p.symm.trans ((divide _ _ (subset_univ (young b g))).trans
      (List.Perm.append_left _ ((divide _ _ sub).trans
        (List.Perm.append_left _ (divide _ _ hi)))))
  · rw [card_sdiff_of_subset hi,cnt,eq];omega
  · intro i v
    have z := (o i).mp (hi v)
    have r := mem_range.mp (ageBound i g b)
    omega
  · intro i v
    have z := (o i).mp (mem_sdiff.mp v).1
    have r := mem_range.mp (ageBound i g b)
    have ne : ageAt b (g i) ≠ 3 :=
      fun e => (mem_sdiff.mp v).2 (lo (mem_filter.mpr ⟨mem_univ i,e⟩))
    omega

#print axioms splitWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

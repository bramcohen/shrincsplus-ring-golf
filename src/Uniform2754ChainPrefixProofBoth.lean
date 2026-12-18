import Uniform2754ChainPrefixProofMixed
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

theorem splitWindow {w : Window} (h : Tracks b g w) :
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

theorem gridBound (hu : Width u) (hb : b<11) (h : Tracks b g w) :
    Below (plan g u b) (grid n u b w) := by
  obtain ⟨Z,R,t⟩ := splitWindow h
  let f := tickets g u b
  let rest : Half := (startRate u b,startRate u b)
  have pr : 0 ≤ rest := by
    have s : 0 ≤ startRate u b := by unfold startRate;positivity
    exact ⟨s,s⟩
  have sr : Safe (List.replicate R.toList.length rest) := by
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    exact pr
  have join {xs ys : List Half} (x : Safe xs) (y : Safe ys) : Safe (xs ++ ys) := by
    intro i hi
    exact (List.mem_append.mp hi).elim (x i) (y i)
  have good (S : Finset (Fin n)) : Safe (S.toList.map f) := safeMap _ (posRate g u b) _
  have yp := grouped hu hb h.reach 2 w.ty (Or.inl rfl) h.capY
    h.ty (atAge b g 2) (fun i hi => Or.inl (mem_filter.mp hi).2)
  have zp := grouped hu hb h.reach 3 w.tz (Or.inr rfl) h.capZ
    h.tz Z (fun i hi => (t.zAge i hi).imp_right (fun eq => ⟨rfl,eq⟩))
  have rp := repeated f (posRate g u b) R.toList rest
    (fun i hi => spare hu hb h.reach.1 i (t.oldAge i (mem_toList.mp hi)))
  have kp := repeated f (posRate g u b) (young b g).toList 0
    (fun i hi => quiet hu hb h.reach.1 i (mem_toList.mp hi))
  have zr := attach (good Z) sr zp rp
  have yzr := attach (good (atAge b g 2)) (join (groupSafe 3 w.tz Z.card) sr) yp zr
  have all := attach (good (young b g)) (join (groupSafe 2 w.ty (atAge b g 2).card) (join (groupSafe 3 w.tz Z.card) sr)) kp yzr
  rw [length_toList R,t.restCount,t.zCount,h.y] at all
  have ord : (plan g u b).Perm (((young b g).toList ++ ((atAge b g 2).toList ++
      (Z.toList ++ R.toList))).map f) := by
    rw [plan,List.ofFn_eq_map]
    exact t.order.map f
  apply exchange ord
  simp only [List.map_append]
  intro F hF a l
  have eq := all F hF a l
  rw [noneLeft] at eq
  exact eq

theorem blockPrice (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (F : ℕ → ℕ → ℚ) (hF : ∀ i j, 0 ≤ F i j) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p false) (load p true)) ≤
      schedule (grid n u b w) F 0 0 := by
  rw [objective]
  exact gridBound hu hb h F hF 0 0

theorem entryPrice (hu : Width u) (hb : b<11) (h : Tracks b g w) (a l : ℕ) :
    mass (plan g u b) a l ≤ mass (grid n u b w) a l :=
  gridBound hu hb h _ (fun i j => by split <;> norm_num) 0 0


#print axioms blockPrice
#print axioms entryPrice
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

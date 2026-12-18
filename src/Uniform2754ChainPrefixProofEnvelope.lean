import Uniform2754ChainPrefixProofBands
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def grid (n u b k r : ℕ) : List Half :=
  List.replicate (min 2 r) (each 4) ++ (List.replicate (r-min 2 r) (each 1) ++
    List.replicate (n-k-r) (startRate u b,startRate u b))

theorem envelope (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    Below (plan g u b) (grid n u b w.k r) := by
  obtain ⟨S,s,v,e,old⟩ := fill h r lo hi
  have sub : hot b g 2 ∪ hot b g 3 ⊆ S := by
    apply Subset.trans _ s
    intro i
    simp only [hot,recent,mem_union,mem_filter]
    tauto
  have small : (hot b g 2 ∪ hot b g 3).card ≤ min 2 r := by
    refine le_min ?_ ((card_le_card sub).trans e.le)
    exact (card_union_le _ _).trans (add_le_add (hotSize h.reach 2 (by decide))
      (hotSize h.reach 3 (by decide)))
  obtain ⟨T,ts,st,ct⟩ := exists_subsuperset_card_eq sub small ((min_le_right _ r).trans e.ge)
  let O := (univ \ atAge b g 0) \ S
  let C := atAge b g 0
  let f := tickets g u b
  let rest : Half := (startRate u b,startRate u b)
  have rp := repeated f (posRate g u b) O.toList rest
    (fun i h' => spare hu hb h.reach.1 i (old i (mem_toList.mp h')))
  have tp := repeated f (posRate g u b) T.toList (each 4)
    (fun i _ => (uniform hu hb h.reach i).1)
  have sp := repeated f (posRate g u b) (S \ T).toList (each 1)
    (fun i hi => (uniform hu hb h.reach i).2
      (fun t => (mem_sdiff.mp (mem_toList.mp hi)).2 (ts t)))
  have kp := repeated f (posRate g u b) C.toList 0
    (fun i hi => quiet hu hb h.reach.1 i (mem_union.mpr (.inl (mem_toList.mp hi))))
  have rep {z : Half} (y : 0 ≤ z) (a : ℕ) : Safe (List.replicate a z) := by
    intro i p
    rw [(List.mem_replicate.mp p).2];exact y
  have join {xs ys : List Half} (x : Safe xs) (y : Safe ys) : Safe (xs ++ ys) := by
    intro i p;exact (List.mem_append.mp p).elim (x i) (y i)
  have good (A : Finset (Fin n)) : Safe (A.toList.map f) := safeMap _ (posRate g u b) _
  have pos (i) : 0 ≤ each i := by
    have a : (0:ℚ) ≤ (i:ℚ)/2048 := by positivity
    exact ⟨a,a⟩
  have positiveRest : 0 ≤ startRate u b := by unfold startRate;positivity
  have rr : Safe (List.replicate O.toList.length rest) := rep ⟨positiveRest,positiveRest⟩ _
  have sr := attach (good (S \ T)) rr sp rp
  have tr := attach (good T) (join (rep (pos 1) _) rr) tp sr
  have all := attach (good C) (join (rep (pos 4) _) (join (rep (pos 1) _) rr)) kp tr
  have order : (List.finRange n).Perm (C.toList ++ (T.toList ++ ((S \ T).toList ++ O.toList))) := by
    have p : (univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [←List.toFinset_finRange];exact List.toFinset_toList (List.nodup_finRange _)
    refine p.symm.trans ((divide _ _ (subset_univ C)).trans (List.Perm.append_left _ ?_))
    refine (divide _ _ v).trans ?_
    rw [←List.append_assoc]
    exact (divide _ _ st).append_right _
  rw [plan,List.ofFn_eq_map]
  apply exchange (order.map f)
  simp only [List.map_append]
  intro F hF a l
  have z := all F hF a l
  have co : O.card = n-w.k-r := by
    rw [show O=(univ \ atAge b g 0) \ S from rfl,card_sdiff_of_subset v,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k,e]
  simp only [noneLeft,length_toList,card_sdiff_of_subset st,e,ct,co] at z
  exact z

#print axioms envelope
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

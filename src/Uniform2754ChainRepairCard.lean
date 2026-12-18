import Uniform2754ChainRepairGather
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [DecidableEq H] {s q z r g : ℕ} {d : Fin 4} {A : Finset H}
    {xs : Row H} {ys : List (Row H)} {ds : List (Fin 4)}

theorem allowed.card (h : allowed s d r g A xs) :
    (joinSet A xs).card=A.card+xs.length ∧ xs.length ≤ r := by
  induction xs generalizing r g A with
  | nil => simp [joinSet]
  | cons y ys ih =>
    cases r with
    | zero => simp [allowed] at h
    | succ r =>
      obtain ⟨j,t⟩ := y
      rw [allowed] at h
      have m := ih h.2.2.2.2
      rw [card_insert_of_notMem h.2.1] at m
      have e : joinSet A ((j,t)::ys) = joinSet (insert j A) ys := by
        ext k
        simp [joinSet]
      rw [e,List.length_cons]
      omega

theorem request.card (h : request s d g A xs) :
    (joinSet A xs).card=A.card+xs.length ∧ xs.length ≤ 2 := by
  rcases h with h | ⟨_,i,t,rfl,n,_⟩
  · exact h.card
  simp [joinSet,card_insert_of_notMem n]

theorem schedule.card (h : schedule s q z ds A ys) :
    (joinSet A ys.flatten).card=A.card+ys.flatten.length ∧ ys.flatten.length≤2*ds.length ∧
      ys.length=ds.length := by
  induction ds generalizing A ys with
  | nil =>
    cases ys with
    | nil => simp [joinSet]
    | cons => simp [schedule] at h
  | cons d ds ih =>
    cases ys with
    | nil => simp [schedule] at h
    | cons xs ys =>
      rw [schedule] at h
      have m := h.1.card
      have n := ih h.2
      have e : joinSet A (xs::ys).flatten = joinSet (joinSet A xs) ys.flatten := by
        ext k
        simp [joinSet]
      rw [e,List.flatten_cons,List.length_append,List.length_cons,List.length_cons]
      omega

theorem schedule.distinct (h : schedule s q z ds A ys) :
    (ys.flatten.map Prod.fst).Nodup ∧ Disjoint A (ys.flatten.map Prod.fst).toFinset := by
  have k := h.card.1
  unfold joinSet at k
  have e := card_union_le A (ys.flatten.map Prod.fst).toFinset
  have f := List.toFinset_card_le (l:=ys.flatten.map Prod.fst)
  rw [List.length_map] at f
  constructor
  · refine (Multiset.toFinset_card_eq_card_iff_nodup (m:=(⟦ys.flatten.map Prod.fst⟧ : Multiset H))).mp ?_
    change (ys.flatten.map Prod.fst).toFinset.card = (ys.flatten.map Prod.fst).length
    rw [List.length_map];omega
  exact card_union_eq_card_add_card.mp (by omega)
#print axioms schedule.distinct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair


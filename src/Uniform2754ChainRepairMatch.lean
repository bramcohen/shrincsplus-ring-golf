import Uniform2754ChainRepairGather
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H]
variable {A R K T : Finset H}

/-- A and R are the ordinary and marked populations. K comprises the retained centers.
T holds future labels other than K. A fixed set L of marked labels is reused. -/
def parts (A R T : Finset H) := (T ∩ A,T ∩ R,T \ (A ∪ R))

omit [Fintype H] in
theorem reconstruct (A R T : Finset H) :
    (parts A R T).1 ∪ (parts A R T).2.1 ∪ (parts A R T).2.2 = T := by
  unfold parts
  rw [←inter_union_distrib_left]
  ext i; simp only [mem_union,mem_inter,mem_sdiff];tauto

omit [Fintype H] in
theorem partition (dis : Disjoint A R) (T : Finset H) :
    (T ∩ A).card + (T ∩ R).card + (T \ (A ∪ R)).card = T.card := by
  rw [←card_union_of_disjoint (show Disjoint (T ∩ A) (T ∩ R) from
      dis.mono inter_subset_right inter_subset_right),←inter_union_distrib_left,
      add_comm,card_sdiff_add_card_inter]

theorem reuseCounts (dis : Disjoint A R) (sub : K ⊆ A)
    (L : Finset H) (r h : ℕ) (S : Finset (Finset H))
    (ok : ∀ T∈S, Disjoint K T ∧ T.card=h ∧ T∩R=L ∧ (T∩A).card=r) :
    S.card * h.factorial ≤
      (A.card-K.card).choose r * h.descFactorial (L.card+r) *
        (Fintype.card H - A.card - R.card).descFactorial (h-(L.card+r)) := by
  rcases S.eq_empty_or_nonempty with e | ⟨T,ht⟩
  · simp [e]
  have enough : L.card+r ≤ h := by
    obtain ⟨_,m,l,a⟩ := ok T ht
    have e := partition dis T
    rw [m,l,a] at e;omega
  let fresh := h-(L.card+r)
  let P := (A \ K).powersetCard r ×ˢ ((A ∪ R)ᶜ).powersetCard fresh
  have cover : S ⊆ P.image (fun t => t.1 ∪ L ∪ t.2) := by
    intro U hu
    obtain ⟨d,m,l,a⟩ := ok U hu
    have e := partition dis U
    rw [m,l,a] at e
    refine mem_image.mpr ⟨(U ∩ A,U \ (A ∪ R)),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨?_,a⟩,mem_powersetCard.mpr ⟨?_,by dsimp only [fresh];omega⟩⟩,?_⟩
    · intro i hi
      obtain ⟨iU,iA⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨iA,disjoint_right.mp d iU⟩
    · exact fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
    change U ∩ A ∪ L ∪ (U \ (A ∪ R)) = U
    rw [←l]
    exact reconstruct ..
  have bound := (card_le_card cover).trans card_image_le
  unfold P at bound
  rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub,card_compl,
    card_union_of_disjoint dis,←Nat.sub_sub] at bound
  refine (Nat.mul_le_mul_right h.factorial bound).trans ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose (Fintype.card H - A.card - R.card)]
  have e := Nat.factorial_mul_descFactorial enough
  unfold fresh
  exact le_of_eq (by rw [←e]; ring)

omit [Fintype H] in
theorem netSupport (dis : Disjoint A R) (T : Finset H) :
    (A ∪ R ∪ T).card =
      A.card+R.card+(T.card-((T ∩ R).card + (T ∩ A).card)) := by
  have e := partition dis T
  rw [←union_sdiff_self_eq_union,card_union_of_disjoint disjoint_sdiff,
    card_union_of_disjoint dis]
  omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

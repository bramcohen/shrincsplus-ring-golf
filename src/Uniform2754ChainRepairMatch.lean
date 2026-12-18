import Uniform2754ChainRepairCard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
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
#print axioms reuseCounts
#print axioms netSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair


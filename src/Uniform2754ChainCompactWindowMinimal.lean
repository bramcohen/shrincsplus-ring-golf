import Uniform2754ChainCompactWindowPivotal
import Uniform2754OutsideTripleDestinationJointMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal
open Finset Function Contacts DestinationGuard
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option maxRecDepth 22000
variable {I X B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {C : I → X → B → Prop} {A : I → X} {Z S : Finset I}

def enough (C : I → X → B → Prop) (A : I → X) (Z S : Finset I) :=
  ∀ b,∃ i ∈ Z ∪ S,C i (A i) b

def selected (C : I → X → B → Prop) (A : I → X) (Z S : Finset I) :=
    Disjoint Z S ∧ enough C A Z S ∧ ∀ i ∈ S,¬enough C A Z (S.erase i)

theorem choose (Z : Finset I) (h : Pivotal.live C A) :
    ∃ S : Finset I,selected C A Z S := by
  let U := univ \ Z
  let T := U.powerset.filter (enough C A Z)
  have ne : T.Nonempty := by
    refine ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩⟩
    intro b
    obtain ⟨i,x⟩ := h b
    exact ⟨i,mem_union.mpr (by
      by_cases p : i ∈ Z
      · exact Or.inl p
      exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,p⟩)),x⟩
  obtain ⟨S,mem,best⟩ := exists_min_image T Finset.card ne
  obtain ⟨sub,hit⟩ := mem_filter.mp mem
  have contain := mem_powerset.mp sub
  refine ⟨S,disjoint_left.mpr (fun i hi hS => (mem_sdiff.mp (contain hS)).2 hi),hit,?_⟩
  intro i hi yes
  have hs := (erase_subset i S).trans contain
  have bad := best (S.erase i) (mem_filter.mpr ⟨mem_powerset.mpr hs,yes⟩)
  exact (card_erase_lt_of_mem hi).not_ge bad

theorem separate (h : selected C A Z S) (i : I) (hi : i ∈ S) :
    ∃ b,C i (A i) b ∧ ∀ j ∈ Z ∪ S,j≠i → ¬C j (A j) b := by
  have fail := h.2.2 i hi
  unfold enough at fail
  obtain ⟨b,no⟩ := not_forall.mp fail
  obtain ⟨j,hj,g⟩ := h.2.1 b
  have blocked (l) (hl : l ∈ Z ∪ S) (ne : l≠i) : ¬C l (A l) b := by
    intro hit
    exact no ⟨l,mem_union.mpr ((mem_union.mp hl).imp_right fun s => mem_erase.mpr ⟨ne,s⟩),hit⟩
  have e : j=i := Classical.byContradiction fun ne => blocked j hj ne g
  subst j
  exact ⟨b,g,blocked⟩

theorem card [Fintype X] [Nonempty X] (h : selected C A Z S) : S.card ≤ Fintype.card B := by
  have cover : Pivotal.live (fun i x b => i ∈ Z ∪ S ∧ C i x b) A := h.2.1
  have bound := Pivotal.count S cover
  have sub : S ⊆ S.filter (Pivotal.key (fun i x b => i ∈ Z ∪ S ∧ C i x b) A) := by
    intro i hi
    obtain ⟨b,g,e⟩ := separate h i hi
    exact mem_filter.mpr ⟨hi,b,fun j ne f => e j f.1 ne f.2⟩
  exact (card_le_card sub).trans bound

theorem stable {i : I} (hi : i ∉ Z ∪ S) (x : X) :
    selected C (update A i x) Z S ↔ selected C A Z S := by
  have eq (T : Finset I) (sub : T ⊆ S) :
      enough C (update A i x) Z T ↔ enough C A Z T := by
    refine forall_congr' fun b => exists_congr fun j => ?_
    by_cases e : j ∈ Z ∪ T
    · have ne : j≠i := by
        rintro rfl
        exact hi (mem_union.mpr ((mem_union.mp e).imp_right fun h => sub h))
      rw [update_of_ne ne]
    simp [e]
  unfold selected
  rw [eq S (Subset.refl _)]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j =>
    forall_congr' fun hj => not_congr (eq _ (erase_subset j S))))

theorem positive (Z : Finset I) (C : I → X → B → Prop) (A : I → X) :
    Masks.ind (Pivotal.live C A) ≤
      ∑ S ∈ (univ \ Z).powerset, Masks.ind (selected C A Z S) := by
  have nn (S) (_ : S ∈ (univ \ Z).powerset) : 0 ≤ Masks.ind (selected C A Z S) := by
    unfold Masks.ind;split <;> norm_num
  by_cases live : Pivotal.live C A
  · obtain ⟨S,h⟩ := choose Z live
    have mem : S ∈ (univ \ Z).powerset := mem_powerset.mpr fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _,fun hz => disjoint_left.mp h.1 hz hi⟩
    refine le_trans ?_ (single_le_sum nn mem)
    simp [Masks.ind,h,live]
  simpa [Masks.ind,live] using sum_nonneg nn

theorem joint (Z : Finset I) (a : I → End) (b : End) (y : Site) :
    Masks.ind (Guard a b ∧ repaired y a) ≤
      ∑ S ∈ (univ \ Z).powerset, Masks.ind (selected (fun _ x => DestinationGuard.covers x b y) a Z S) := by
  have eq : Guard a b ∧ repaired y a ↔ Pivotal.live (fun _ x => DestinationGuard.covers x b y) a := by
    rw [Masks.splitGuard]
    constructor
    · rintro ⟨g,f⟩ (i|⟨j,k⟩)
      · exact g i
      exact f j k
    intro h
    exact ⟨fun i => h (.inl i), fun j k => h (.inr (j,k))⟩
  rw [eq]
  exact positive _ _ _

#print axioms joint
#print axioms stable
#print axioms card
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal

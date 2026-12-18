import Uniform2754SmallDueWindow
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}
namespace Duty
theorem paint (h : Restrict b g) (a t : ℕ) (s : Finset H) (l : a<4)
    (x : marked b g a ⊆ s) (v : fullWithin s.card t) (m : coveredBy b g a t) :
    Nonempty (Paint b g a t s) := by
  have d := v.1
  have n : (marked b g a).card ≤ t := by
    interval_cases t
    · apply le_of_eq;apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨e,f⟩ := mem_filter.mp hj
      have z := m j (mem_filter.mp e).2
      have c := (legalAge (h.1 j)).2
      change badge (g j) ≤ 1 at z
      omega
    · apply card_le_one.mpr
      intro j hj k hk
      have y (u) (hu : u ∈ marked b g a) : ageAt b (g u)=a ∧ badge (g u)=2 := by
        obtain ⟨e,f⟩ := mem_filter.mp hu
        have z := (mem_filter.mp e).2
        have r := m u z
        change badge (g u)≤2 at r
        have c := (legalAge (h.1 u)).2
        exact ⟨z,by omega⟩
      obtain ⟨p,q⟩ := y _ hj
      obtain ⟨i,u⟩ := y _ hk
      exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
    exact smallMarks h a l
  obtain ⟨B,mb,bs,cb⟩ := exists_subsuperset_card_eq x
    (le_min n (card_le_card x)) (min_le_right _ _)
  have sub : highest b g a ⊆ B := by
    intro j hj
    obtain ⟨p,y⟩ := mem_filter.mp hj
    exact mb (mem_filter.mpr ⟨p,by omega⟩)
  have z : (highest b g a).card ≤ if t=2 then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨p,y⟩ := mem_filter.mp hj
      obtain ⟨q,u⟩ := mem_filter.mp hk
      have := (mem_filter.mp p).2
      have := (mem_filter.mp q).2
      exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
    apply le_of_eq;apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨p,y⟩ := mem_filter.mp hj
    have c := m j (mem_filter.mp p).2
    unfold budget at c
    split_ifs at c <;> omega
  obtain ⟨T,ht,tb,ct⟩ := exists_subsuperset_card_eq sub z (by
    have := v.2;split <;> omega)
  exact ⟨⟨B,T,bs,tb,mb,ht,cb,ct⟩⟩
structure Snapshot (b : ℕ) (g : H → Status) (w : Window) where
  X : Finset H
  Y : Finset H
  Z : Finset H
  h : FullFits b g w
  cx : X.card=w.x
  cy : Y.card=w.y
  cz : Z.card=w.z
  mx : marked b g 1 ⊆ X
  my : marked b g 2 ⊆ Y
  mz : marked b g 3 ⊆ Z
  ax : X ⊆ atAge b g 1
  ay : Y ⊆ atAge b g 2
  az : Z ⊆ univ \ (atAge b g 0 ∪ X ∪ Y)
  allZ : atAge b g 3 ⊆ Z


theorem snapshot (h : FullFits b g w) : Nonempty (Snapshot b g w) := by
  let X := atAge b g 1
  let Y := atAge b g 2
  let Z := atAge b g 3
  have ax : X ⊆ atAge b g 1 := Subset.refl _
  have ay : Y ⊆ atAge b g 2 := Subset.refl _
  have az : Z ⊆ atAge b g 3 := Subset.refl _
  have cx : X.card=w.x := h.x
  have cy : Y.card=w.y := h.y
  have dis : Disjoint (atAge b g 0 ∪ X ∪ Y) Z := by
    rw [disjoint_union_left,disjoint_union_left]
    exact ⟨⟨separateAges (Subset.refl _) az (by decide),separateAges ax az (by decide)⟩,
      separateAges ay az (by decide)⟩
  have sub : Z ⊆ univ \ (atAge b g 0 ∪ X ∪ Y) := by
    intro j t;exact mem_sdiff.mpr ⟨mem_univ _,fun e => disjoint_left.mp dis e t⟩
  have v : w.z ≤ (univ \ (atAge b g 0 ∪ X ∪ Y)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_union_of_disjoint (disjoint_union_left.mpr ⟨separateAges (Subset.refl _) ay (by decide),
        separateAges ax ay (by decide)⟩),
      card_union_of_disjoint (separateAges (Subset.refl _) ax (by decide)),h.k,cx,cy]
    have := h.size;omega

  obtain ⟨L,t,q,r⟩ := exists_subsuperset_card_eq sub h.z v
  exact ⟨⟨X,Y,L,h,cx,cy,r,filter_subset _ _,filter_subset _ _,(filter_subset _ _).trans t,ax,ay,q,t⟩⟩
structure Palette (b : ℕ) (g : H → Status) (w : Window) extends Snapshot b g w where
  yellow : Paint b g 2 w.ty Y
  blue : Paint b g 3 w.tz Z
theorem colorAll (h : FullFits b g w) : Nonempty (Palette b g w) := by
  obtain ⟨s⟩ := snapshot h
  obtain ⟨y⟩ := paint h.reach 2 w.ty s.Y (by decide) s.my (by rw [s.cy];exact h.capY) h.ty
  obtain ⟨z⟩ := paint h.reach 3 w.tz s.Z (by decide) s.mz (by rw [s.cz];exact h.capZ) h.tz
  exact ⟨⟨s,y,z⟩⟩

#print axioms colorAll
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

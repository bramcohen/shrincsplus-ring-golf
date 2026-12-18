import Alias29ContactsPairWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}

def marked (b : ℕ) (g : H → Status) (a : ℕ) :=
  (atAge b g a).filter fun j => badge (g j) ≠ 1

theorem smallMarks (h : Restrict b g) (a : ℕ) (l : a<4) :
    (marked b g a).card ≤ 2 := by
  let s := marked b g a
  have sub : s.image (fun j => badge (g j)) ⊆ ({2,4} : Finset ℕ) := by
    intro v e
    obtain ⟨j,t,rfl⟩ := mem_image.mp e
    have n := (mem_filter.mp t).2
    have p := (legalAge (h.1 j)).2
    simp;omega
  have inj : Set.InjOn (fun j => badge (g j)) (↑s : Set H) := by
    intro j tj k tk e
    obtain ⟨p,u⟩ := mem_filter.mp tj
    obtain ⟨q,v⟩ := mem_filter.mp tk
    have x := (mem_filter.mp p).2
    have y := (mem_filter.mp q).2
    exact h.2 j k (x ▸ l) (x.trans y.symm) u e
  have p := card_le_card sub
  rw [card_image_of_injOn inj] at p
  exact p.trans (by decide)

theorem keep (h : Restrict b g) (a : ℕ) (l : a<4) :
    ∃ s, marked b g a ⊆ s ∧ s ⊆ atAge b g a ∧ s.card=min 4 (atAge b g a).card := by
  have sub : marked b g a ⊆ atAge b g a := filter_subset _ _
  exact exists_subsuperset_card_eq sub
    (le_min ((smallMarks h a l).trans (by decide)) (card_le_card sub)) (min_le_right _ _)

structure Snapshot (b : ℕ) (g : H → Status) (w : Window) where
  X : Finset H
  Y : Finset H
  Z : Finset H
  h : Fits b g w
  cx : X.card=w.x
  cy : Y.card=w.y
  cz : Z.card=w.z
  mx : marked b g 1 ⊆ X
  my : marked b g 2 ⊆ Y
  mz : marked b g 3 ⊆ Z
  ax : X ⊆ atAge b g 1
  ay : Y ⊆ atAge b g 2
  az : Z ⊆ univ \ (atAge b g 0 ∪ X ∪ Y)
  allZ : w.z<4 → atAge b g 3 ⊆ Z

theorem separateAges {i j : ℕ} {A B : Finset H} (x : A ⊆ atAge b g i)
    (y : B ⊆ atAge b g j) (z : i ≠ j) : Disjoint A B := by
  apply disjoint_left.mpr
  intro c h k
  exact z (((mem_filter.mp (x h)).2.symm).trans (mem_filter.mp (y k)).2)

theorem snapshot (h : Fits b g w) : Nonempty (Snapshot b g w) := by
  obtain ⟨X,mx,ax,cx⟩ := keep h.reach 1 (by decide)
  obtain ⟨Y,my,ay,cy⟩ := keep h.reach 2 (by decide)
  obtain ⟨Z,mz,az,cz⟩ := keep h.reach 3 (by decide)
  rw [h.x] at cx;rw [h.y] at cy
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
  obtain ⟨L,t,q,r⟩ := exists_subsuperset_card_eq sub (cz.le.trans h.z) v
  refine ⟨⟨X,Y,L,h,cx,cy,r,mx,my,mz.trans t,ax,ay,q,?_⟩⟩
  intro z
  have e := h.z
  have a := eq_of_subset_of_card_le az (by omega)
  exact a ▸ t
#print axioms snapshot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

import Alias29ContactsPairWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10800
section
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

section
section
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}

def highest (b : ℕ) (g : H → Status) (a : ℕ) :=
  (atAge b g a).filter fun j => badge (g j) = 4

structure Paint (b : ℕ) (g : H → Status) (a t : ℕ) (S : Finset H) where
  main : Finset H
  top : Finset H
  sub : main ⊆ S
  small : top ⊆ main
  cost : marked b g a ⊆ main
  more : highest b g a ⊆ top
  n : main.card = min t S.card
  k : top.card = if t=2 then 1 else 0

theorem paint (h : Restrict b g) (a t : ℕ) (s : Finset H) (l : a<4)
    (x : marked b g a ⊆ s) (v : within s.card t) (m : coveredBy b g a t) :
    Nonempty (Paint b g a t s) := by
  have d := v.2.1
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
    have := v.2.2;split <;> omega)
  exact ⟨⟨B,T,bs,tb,mb,ht,cb,ct⟩⟩
#print axioms paint
end

variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}
variable {R : Type} [CommMonoid R]

def palette (t n : ℕ) (F : ℕ → R) :=
  let u := min t n
  let o := if t=2 then 1 else 0
  F 1 ^ (n-u) * (F 2 ^ (u-o) * F 4 ^ o)

namespace Paint
variable {a t : ℕ} {S : Finset H} (p : Paint b g a t S)
def color (j : H) : ℕ := if j∈p.top then 4 else if j∈p.main then 2 else 1

theorem valid (j : H) : p.color j=1 ∨ p.color j=2 ∨ p.color j=4 := by
  unfold color;split_ifs <;> simp

theorem dominates (j : H) (l : Legal b (g j)) (h : ageAt b (g j)=a) :
    badge (g j) ≤ p.color j := by
  have z := (legalAge l).2
  have u : j ∈ atAge b g a := mem_filter.mpr ⟨mem_univ _,h⟩
  have v : badge (g j)≠1 → j∈p.main := fun n => p.cost (mem_filter.mpr ⟨u,n⟩)
  have m : badge (g j)=4 → j∈p.top := fun n => p.more (mem_filter.mpr ⟨u,n⟩)
  unfold color
  split
  · omega
  rename_i no
  split
  · have x := mt m no;omega
  rename_i nf
  have r := mt v nf;omega

theorem product (f : H → R) (F : ℕ → R) (h : ∀ j ∈ S, f j=F (p.color j)) :
    (∏ j ∈ S, f j) = palette t S.card F := by
  have x (j) (e : j ∈ S \ p.main) : f j=F 1 := by
    obtain ⟨s,m⟩ := mem_sdiff.mp e
    rw [h j s,color,if_neg (mt (fun a => p.small a) m),if_neg m]
  have y (j) (e : j ∈ p.main \ p.top) : f j=F 2 := by
    obtain ⟨s,m⟩ := mem_sdiff.mp e
    rw [h j (p.sub s),color,if_neg m,if_pos s]
  have z (j) (e : j∈p.top) : f j=F 4 := by
    rw [h j (p.sub (p.small e)),color,if_pos e]
  rw [←prod_sdiff p.sub,←prod_sdiff p.small,prod_congr rfl x,prod_congr rfl y,prod_congr rfl z,
    prod_const,prod_const,prod_const,card_sdiff_of_subset p.sub,card_sdiff_of_subset p.small,p.n,p.k]
  rfl
end Paint

structure Palette (b : ℕ) (g : H → Status) (w : Window) extends Snapshot b g w where
  yellow : Paint b g 2 w.ty Y
  blue : Paint b g 3 w.tz Z
theorem colorAll (h : Fits b g w) : Nonempty (Palette b g w) := by
  obtain ⟨s⟩ := snapshot h
  obtain ⟨y⟩ := paint h.reach 2 w.ty s.Y (by decide) s.my (by rw [s.cy];exact h.capY) h.ty
  obtain ⟨z⟩ := paint h.reach 3 w.tz s.Z (by decide) s.mz (by rw [s.cz];exact h.capZ) h.tz
  exact ⟨⟨s,y,z⟩⟩
#print axioms Paint.product
#print axioms colorAll
end

variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}
variable {R : Type} [CommMonoid R]

def blockProduct (w : Window) (q : ℕ) (k x : R) (y z : ℕ → R) (spare : R) :=
  k^w.k * x^w.x * palette w.ty w.y y * palette w.tz w.z z * spare^(q-w.k-w.x-w.y-w.z)

namespace Palette
variable (p : Palette b g w)
def active := atAge b g 0 ∪ p.X ∪ p.Y ∪ p.Z
def assign (c x : R) (y z : ℕ → R) (spare : R) (j : H) :=
  if j∈atAge b g 0 then c else if j∈p.X then x else if j∈p.Y then y (p.yellow.color j)
  else if j∈p.Z then z (p.blue.color j) else spare

theorem disjX : Disjoint (atAge b g 0) p.X := separateAges (Subset.refl _) p.ax (by decide)
theorem disjY : Disjoint (atAge b g 0 ∪ p.X) p.Y :=
  disjoint_union_left.mpr ⟨separateAges (Subset.refl _) p.ay (by decide),separateAges p.ax p.ay (by decide)⟩
theorem disjZ : Disjoint (atAge b g 0 ∪ p.X ∪ p.Y) p.Z :=
  disjoint_left.mpr (fun _ u t => (mem_sdiff.mp (p.az t)).2 u)

theorem factor (f : H → R) (c x : R) (y z : ℕ → R) (spare : R)
    (v : ∀ j, f j=p.assign c x y z spare j) :
    (∏ j,f j) = blockProduct w (Fintype.card H) c x y z spare := by
  have k (j) (e : j ∈ atAge b g 0) : f j=c := by simp [v,assign,e]
  have h (j) (e : j∈p.X) : f j=x := by
    have n := disjoint_right.mp p.disjX e
    simp [v,assign,e,n]
  have a (j) (e : j∈p.Y) : f j=y (p.yellow.color j) := by
    have n := disjoint_right.mp p.disjY e
    simp only [mem_union,not_or] at n
    simp [v,assign,e,n]
  have d (j) (e : j∈p.Z) : f j=z (p.blue.color j) := by
    have n := disjoint_right.mp p.disjZ e
    simp only [mem_union,not_or] at n
    simp [v,assign,e,n]
  have u (j) (e : j∈univ \ p.active) : f j=spare := by
    have n := (mem_sdiff.mp e).2
    simp only [active,mem_union,not_or] at n
    simp [v,assign,n]
  rw [←prod_sdiff (subset_univ p.active),mul_comm,prod_congr rfl u,prod_const,
      card_sdiff_of_subset (subset_univ _),card_univ,active,
      prod_union p.disjZ,prod_union p.disjY,prod_union p.disjX,
      card_union_of_disjoint p.disjZ,card_union_of_disjoint p.disjY,card_union_of_disjoint p.disjX,
      p.yellow.product f y a,p.blue.product f z d,prod_congr rfl k,prod_congr rfl h,
      prod_const,prod_const,p.h.k,p.cx,p.cy,p.cz,blockProduct]
  simp only [Nat.sub_add_eq]
end Palette
#print axioms Palette.factor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

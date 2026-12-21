import Uniform2754ChainRepairGapTrailMerge

/-! The same finite set of layouts can be priced at every short-window rate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset Contacts Cover Batch
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} {i : Fin 63} {y : ℤ}

def dayLists (n : ℕ) (i : Fin 63) (y : ℤ) (z : Layout) : Prop :=
  ∃ xs ys : List Tile, z = (y,xs++ys) ∧
    ((front y).Trail i.val y (-1) 0 xs ∧ xs.length ≤ n+2) ∧
    ((back y (i.val+1)).Trail (i.val+1) (2048-y-(i.val+1)) (-1) 0 ys ∧ ys.length ≤ n+2)

def TrailBook (n : ℕ) (i : Fin 63) (U : Finset Layout) : Prop :=
  ∀ z, z ∈ U ↔ ∃ y ∈ starts i, dayLists n i y z

theorem TrailBook.exhaustive {U : Finset Layout} (h : TrailBook n i U) :
    Exhaustive n i U := by
  intro y hy xs ys l r b
  exact (h _).mpr ⟨y,hy,xs,ys,rfl,⟨l,by omega⟩,r,by omega⟩

theorem TrailBook.distinct {U : Finset Layout} (h : TrailBook n i U) :
    ∀ z ∈ U, z.2.Nodup := by
  intro z hz
  obtain ⟨y,_,xs,ys,rfl,⟨l,_⟩,r,_⟩ := (h _).mp hz
  rw [show (i.val:ℤ)=(i.val+1)-1 by omega] at l
  exact clean (by omega) l r

def dayCharge (p : ℤ → Tile → ℚ) (z : Layout) := charge (p z.1) z.2

theorem dayBound (n : ℕ) (hy : y ∈ starts i) {S T : Finset Tile}
    {A B : ℤ → ℤ → ℚ} {p : ℤ → Tile → ℚ}
    (l : Admits (front y) S i.val y (p y) A)
    (r : Admits (back y (i.val+1)) T (i.val+1) (2048-y-(i.val+1)) (p y) B) :
    ∃ U : Finset Layout, (∀ z, z ∈ U ↔ dayLists n i y z) ∧
      (∑ z ∈ U, dayCharge p z) ≤ A (-1) 0 * B (-1) 0 := by
  obtain ⟨ly,ry⟩ := mem_Icc.mp hy
  obtain ⟨X,hx,lx⟩ := count l (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) ly
  obtain ⟨Y,hy,ry'⟩ := count r (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) (by omega)
  let Z := X ×ˢ Y
  let f := fun z : List Tile × List Tile => (y,z.1++z.2)
  refine ⟨Z.image f,?_,?_⟩
  · intro z
    constructor
    · intro m
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp m
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact ⟨a,b,rfl,(hx a).mp ha,(hy b).mp hb⟩
    · rintro ⟨a,b,rfl,ha,hb⟩
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨(hx a).mpr ha,(hy b).mpr hb⟩,rfl⟩
  have eq (a b) : dayCharge p (f (a,b)) = charge (p y) a * charge (p y) b := by
    simp only [dayCharge,f,charge,List.map_append,List.prod_append]
  refine (imagePrice Z f (dayCharge p) ?_).trans ?_
  · rintro ⟨a,b⟩ m
    obtain ⟨ha,hb⟩ := mem_product.mp m
    rw [eq]
    exact mul_nonneg (walkNN l ((hx a).mp ha).1) (walkNN r ((hy b).mp hb).1)
  rw [sum_product]
  simp only [eq,←mul_sum,←sum_mul]
  exact mul_le_mul lx ry' (sum_nonneg fun b hb => walkNN r ((hy b).mp hb).1)
    (l.nonneg _ _ (by omega) (by omega) (by omega) ly)

def DailyBound (i : Fin 63) (p : ℤ → Tile → ℚ) (q : ℚ) : Prop :=
  ∃ P : ℤ → ℚ, (∑ y ∈ starts i, P y) ≤ q ∧
    ∀ y ∈ starts i, ∃ (S T : Finset Tile) (A B : ℤ → ℤ → ℚ),
      Admits (front y) S i.val y (p y) A ∧
      Admits (back y (i.val+1)) T (i.val+1) (2048-y-(i.val+1)) (p y) B ∧
      A (-1) 0 * B (-1) 0 ≤ P y

theorem DailyBound.book (n : ℕ) {p : ℤ → Tile → ℚ} {q : ℚ} (bill : DailyBound i p q) :
    ∃ U, TrailBook n i U ∧ (∑ z ∈ U, dayCharge p z) ≤ q := by
  obtain ⟨P,b,proof⟩ := bill
  have per (y) (m : y ∈ starts i) : ∃ U : Finset Layout, (∀ z, z ∈ U ↔ dayLists n i y z) ∧
      (∑ z ∈ U,dayCharge p z) ≤ P y := by
    obtain ⟨S,T,A,B,l,r,v⟩ := proof y m
    obtain ⟨U,h,u⟩ := dayBound (p := p) n m l r
    exact ⟨U,h,u.trans v⟩
  choose! U spec le using per
  refine ⟨(starts i).biUnion U,?_,?_⟩
  · intro z
    rw [mem_biUnion]
    exact exists_congr fun y => and_congr_right fun m => spec y m z
  have dis : Set.PairwiseDisjoint (starts i : Set ℤ) U := by
    intro y my z mz ne
    apply disjoint_left.mpr
    intro a u v
    obtain ⟨_,_,rfl,_⟩ := (spec y my _).mp u
    obtain ⟨_,_,e,_⟩ := (spec z mz _).mp v
    exact ne (congrArg Prod.fst e)
  rw [sum_biUnion dis]
  exact (sum_le_sum le).trans b

theorem TrailBook.bound {U : Finset Layout} (book : TrailBook n i U)
    {p : ℤ → Tile → ℚ} {q : ℚ} (bill : DailyBound i p q) :
    (∑ z ∈ U, dayCharge p z) ≤ q := by
  obtain ⟨V,v,h⟩ := bill.book n
  rw [show U = V by ext z; exact (book z).trans (v z).symm]
  exact h

#print axioms TrailBook.exhaustive
#print axioms TrailBook.distinct
#print axioms TrailBook.bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk

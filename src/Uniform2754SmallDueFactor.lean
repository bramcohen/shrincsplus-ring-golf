import Uniform2754SmallDuePalette
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10400
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}
variable {R : Type} [CommMonoid R]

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
/-- Common dominance rule for both entry slots and both terminal charges. -/
theorem dominate (A : ℕ → ℕ → ℚ) (s : ℚ)
    (mono : ∀ a : ℕ, a=2 ∨ a=3 → ∀ i j, 1  ≤  i → i  ≤  j → j  ≤  4 → A a i  ≤  A a j)
    (one : ∀ t, A 1 t = 0)
    (zero : ∀ t, A 0 t=0)
    (old : ∀ t, A 4 t ≤ s ∧ A 4 t ≤ A 3 1)
    (spare : 0 ≤ s)
    (young : 0 ≤ A 3 1 ∧ A 2 1  ≤  A 3 1)
    (j : H) :
    A (ageAt b (g j)) (badge (g j))  ≤ 
      p.assign 0 0 (A 2) (A 3) s j := by
  have h := p.h.reach.1 j
  have d := (legalAge h).2
  unfold assign
  split
  · rename_i z;rw [(mem_filter.mp z).2,zero]
  rename_i e
  split
  · rename_i z;rw [(mem_filter.mp (p.ax z)).2,one]
  rename_i x
  split
  · rename_i z
    have a := (mem_filter.mp (p.ay z)).2
    have := p.yellow.valid j
    rw [a]
    exact mono _ (Or.inl rfl) _ _ (by omega) (p.yellow.dominates _ h a) (by omega)
  rename_i y
  have l : ageAt b (g j) ≠ 0 := fun v => e (mem_filter.mpr ⟨mem_univ _,v⟩)
  have u : ageAt b (g j) ≤ 4 := by cases g j <;> simp [ageAt]
  have a : ageAt b (g j) ≠ 2 := by
    have eq := eq_of_subset_of_card_le p.ay (by rw [p.cy,p.h.y])
    rw [eq] at y
    exact fun z => y (mem_filter.mpr ⟨mem_univ _,z⟩)
  split
  · have c := p.blue.valid j
    have v := mono 3 (Or.inr rfl) 1 (p.blue.color j) (by decide) (by omega) (by omega)
    have t : ageAt b (g j)=1 ∨ ageAt b (g j)=2 ∨ ageAt b (g j)=3 ∨ ageAt b (g j)=4 := by omega
    rcases t with t|t|t|t
    · rw [t,one];exact young.1.trans v
    · exact (a t).elim
    · rw [t];exact mono _ (Or.inr rfl) _ _ (by omega) (p.blue.dominates _ h t) (by omega)
    rw [t];exact (old _).2.trans v
  rename_i z
  have t : ageAt b (g j)=1 ∨ ageAt b (g j)=2 ∨ ageAt b (g j)=3 ∨ ageAt b (g j)=4 := by omega
  rcases t with t|t|t|t
  · rw [t,one];exact spare
  · exact (a t).elim
  · exact (z (p.allZ (mem_filter.mpr ⟨mem_univ _,t⟩))).elim
  rw [t];exact (old _).1
end Palette
#print axioms Palette.dominate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty

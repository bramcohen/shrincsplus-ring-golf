import Alias29ContactsPairPalette
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10400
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

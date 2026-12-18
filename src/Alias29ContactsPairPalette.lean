import Alias29ContactsPairPaint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10800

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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

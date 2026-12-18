import Alias29CoverOpen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
open Contacts Contacts.FrameOf
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {H : Type} (f : FrameOf) (p : Tapes H) (t : ℕ) (g : ℤ)
def marker (i : ℕ) (x : ℤ) (a : H) :=
  0 ≤ x ∧ x ≤ g*size i ∧ f.atSite i (p.pos a (t+i)) (1024+x)
def blocked (h : ℕ) (z : ℤ) := ∃ i < h, ∃ x a, marker f p t g i x a ∧ covers i x h z
theorem oneMore {i n : ℕ} {z : ℤ} (lo : 0 ≤ z) (hi : z < g*size i) (hi' : i<n)
    (old : f.openSite p t n i z) (c : Bool) :
    blocked f p t g (i+1) (2*z+c.toNat) ∨ f.openSite p t n (i+1) (2*z+c.toNat) := by
  obtain ⟨y,r,u,v⟩ := old
  have m (a : H) (b : Bool) (e : step (p.pos a (t+i)) b = step y (f.turnBit c)) :
      blocked f p t g (i+1) (2*z+c.toNat) := by
    have d := bitNat c
    unfold bit at d
    exact ⟨i,lt_add_one _,z+c.toNat,a,⟨by omega,by omega,
      f.otherSite r c b (fun l => v ⟨a,l⟩) e⟩,newCover i z c⟩
  rw [show n-i=n-(i+1)+1 by omega,Contacts.Joined] at u
  rcases u (f.turnBit c) with q|⟨a,e⟩
  · by_cases e : Visited p (t+i+1) (step y (f.turnBit c))
    · obtain ⟨a,e⟩ := e
      rw [p.follows] at e
      exact Or.inl (m a _ e)
    exact Or.inr ⟨_,f.stepSite r c,q,e⟩
  exact Or.inl (m a _ e)

theorem frontier {n : ℕ} (j : ∀ z, 0≤z → z < g → f.openSite p t n 0 z)
    (h : ℕ) (hh : h ≤ n) (z : ℤ) (lo : 0 ≤ z) (hi : z < g*size h) :
    blocked f p t g h z ∨ f.openSite p t n h z := by
  induction h generalizing z with
  | zero =>
    exact Or.inr (j z lo (by simpa [size] using hi))
  | succ i ih =>
    rw [size_succ,mul_left_comm g 2] at hi
    have a : 0 ≤ z/2 := by omega
    have b : z/2 < g*size i := by omega
    obtain ⟨c,e⟩ : ∃ c : Bool, 2*(z/2)+(c.toNat:ℤ) = z := by
      by_cases m : z%2=0
      · exact ⟨false,by simp;omega⟩
      exact ⟨true,by simp;omega⟩
    rw [←e]
    rcases ih (by omega) (z/2) a b with ⟨k,hk,x,l,d,u⟩|s
    · exact Or.inl ⟨k,by omega,x,l,d,extendCover hk u c⟩
    exact oneMore f p t g a b hh s c


theorem origin {d : ℕ} {y z : ℤ} {a b : Site} (ha : f.atSite d a y) (hb : f.atSite d b (y+z)) :
    (FrameOf.mk a f.reverse).atSite 0 b z := by
  unfold FrameOf.atSite at *
  cases e : f.reverse <;> simp only [e,orient,Geometry.same,if_false,if_true,Bool.false_eq_true,
    show size 0=1 by decide,one_mul] at * <;> omega
theorem fromGap {y : ℤ} {xs ys : List (Mark H)} (h : Split f p t y g xs ys) :
    ∃ w : FrameOf, w.reverse = f.reverse ∧ f.atSite 11 w.site y ∧
    ∀ z, 0≤z → z < g → w.openSite p (t+11) (46-t-11) 0 z := by
  obtain ⟨a,e,_,_⟩ := h.needs y le_rfl (by have := h.pos;omega)
  refine ⟨⟨a,f.reverse⟩,rfl,e,?_⟩
  intro z lo hi
  obtain ⟨b,u,v,d⟩ := h.needs (y+z) (by omega) (by omega)
  exact ⟨b,origin f e u,v,d⟩
#print axioms frontier
#print axioms fromGap
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many

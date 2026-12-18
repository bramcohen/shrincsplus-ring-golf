import Alias29ContactsUncovered
namespace Short2755.Primary.RootGame.Alias29.Contacts.FrameOf
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {H : Type} (f : FrameOf) (p : Tapes H) (t : ℕ)
def marker (i : ℕ) (x : ℤ) (a : H) :=
  0 ≤ x ∧ x ≤ size i ∧ f.atSite i (p.pos a (t+i)) (1024+x)
def blocked (h : ℕ) (z : ℤ) := ∃ i < h, ∃ x a, f.marker p t i x a ∧ covers i x h z
def openSite (n h : ℕ) (z : ℤ) :=
  ∃ y, f.atSite h y z ∧ Joined p (n-h) (t+h) y ∧ ¬Visited p (t+h) y

theorem oneMore {i n : ℕ} {z : ℤ} (lo : 0 ≤ z) (hi : z < size i) (hi' : i<n)
    (old : f.openSite p t n i z) (c : Bool) :
    f.blocked p t (i+1) (2*z+c.toNat) ∨ f.openSite p t n (i+1) (2*z+c.toNat) := by
  obtain ⟨y,r,u,v⟩ := old
  have m (a : H) (b : Bool) (e : step (p.pos a (t+i)) b = step y (f.turnBit c)) :
      f.blocked p t (i+1) (2*z+c.toNat) := by
    have d := bitNat c
    unfold bit at d
    exact ⟨i,lt_add_one _,z+c.toNat,a,⟨by omega,by omega,
      f.otherSite r c b (fun l => v ⟨a,l⟩) e⟩,newCover i z c⟩
  rw [show n-i=n-(i+1)+1 by omega,Joined] at u
  rcases u (f.turnBit c) with q|⟨a,e⟩
  · by_cases e : Visited p (t+i+1) (step y (f.turnBit c))
    · obtain ⟨a,e⟩ := e
      rw [p.follows] at e
      exact Or.inl (m a _ e)
    exact Or.inr ⟨_,f.stepSite r c,q,e⟩
  exact Or.inl (m a _ e)

theorem frontier {n : ℕ} (j : Joined p n t f.site) (v : ¬Visited p t f.site)
    (h : ℕ) (hh : h ≤ n) (z : ℤ) (lo : 0 ≤ z) (hi : z < size h) :
    f.blocked p t h z ∨ f.openSite p t n h z := by
  induction h generalizing z with
  | zero =>
    change z < 1 at hi
    rw [show z=0 by omega]
    exact Or.inr ⟨_,f.zeroSite,j,v⟩
  | succ i ih =>
    rw [size_succ] at hi
    have a : 0 ≤ z/2 := by omega
    have b : z/2 < size i := by omega
    obtain ⟨c,e⟩ : ∃ c : Bool, 2*(z/2)+(c.toNat:ℤ) = z := by
      by_cases m : z%2=0
      · exact ⟨false,by simp;omega⟩
      exact ⟨true,by simp;omega⟩
    rw [←e]
    rcases ih (by omega) (z/2) a b with ⟨k,hk,x,l,d,u⟩|s
    · exact Or.inl ⟨k,by omega,x,l,d,extendCover hk u c⟩
    exact oneMore f p t a b hh s c

theorem completeCover {n : ℕ} (j : Joined p n t f.site) (v : ¬Visited p t f.site)
    (z : ℤ) (lo : 0 ≤ z) (hi : z < size n) : f.blocked p t n z := by
  rcases frontier f p t j v n le_rfl z lo hi with h|⟨y,_,d,e⟩
  · exact h
  rw [Nat.sub_self,Joined] at d
  exact (e d).elim
#print axioms completeCover
end
end Short2755.Primary.RootGame.Alias29.Contacts.FrameOf

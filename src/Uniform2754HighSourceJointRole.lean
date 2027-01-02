import Uniform2754HighSourceJointPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2500000
section
def aimed (p : ℤ) (d : ℕ) :=
  cone (size d) p ∨ alt (size d) (2*size d) p

theorem toReach {p z : ℤ} {d j w : ℕ} (a : possible p z (d-j) w) (b : w≠0) :
    Geometry.reaches z (d-j) p := by
  obtain ⟨l,g,h,e⟩ := a.2 b
  exact ⟨l,g,h,by rw [mul_comm];exact e.symm⟩

theorem distant {p : ℤ} {d j w : ℕ} {x : ℤ} (q : aimed p d)
    (l : j<d) (a : possible p (1024+x) (d-j) w) (hx : 0≤x) (ux : x<size j)
    (e : d≤8 ∨ (0<x ∧ d≤9)) : w=0 := by
  by_contra b
  have r := toReach a b
  rw [show d-j=d-j-1+1 by omega] at r
  rw [show d=j+(d-j-1+1) by omega] at q
  rcases q with u|u
  · exact noTarget r hx ux (.inl (by omega)) u
  exact noReturn r hx ux.le (by omega) u

theorem outward {p : ℤ} {d j w : ℕ} (q : aimed p d) (l : j<d) (h : d≤9)
    (a : possible p (2*(1024+size j)) (d-j-1) w) : w=0 := by
  by_contra b
  obtain ⟨z,u,v,e⟩ := a.2 b
  have g : size d = 2*size j*size (d-j-1) := by
    rw [←size_succ,←size_add]
    congr 1
    omega
  have m : Geometry.same (size d-size (d-j-1)+z) p := by
    have a : 2*(1024+size j)*size (d-j-1)+z =
        size d-size (d-j-1)+z+2049*size (d-j-1) := by rw [g];ring
    rw [a] at e
    unfold Geometry.same at *
    omega
  have t : size d ≤ 512 := size_mono h
  have lo := size_mono (by omega : d-j-1≤d)
  rcases q with c|c
  · exact coneExclusion m (by omega) (by omega) c
  exact altExclusion m (by omega) (by omega) c
#print axioms distant
#print axioms outward
end

theorem qualify (s : Shape) (d : ℕ) (p : ℤ) (w : Weights) (lo : 2≤d)
    (e : d≤9 → aimed p d)
    (a : possible p 1024 (d-s.a) w.1)
    (b : possible p 1025 (d-1) w.2.1)
    (c : possible p (2*(1024+size s.b)) (d-s.b-1) w.2.2) : allowed s d p w := by
  have x := a.1
  have y := b.1
  have z := c.1
  have l : s.a≤1 := by cases s <;> decide
  have r : s.b≤1 := by cases s <;> decide
  by_cases g : d≤9
  · have h := e g
    have u := distant (j:=1) (x:=1) h (by omega) b (by decide) (by decide) (.inr ⟨by decide,g⟩)
    have v := outward h (by omega) g c
    unfold allowed
    split
    next t =>
      have m := distant (j:=s.a) (x:=0) h (by omega) a (by decide) (size_pos s.a) (.inl (by omega))
      exact Prod.ext m (Prod.ext u v)
    next t =>
      have dd : d=9 := by omega
      rw [if_pos dd]
      exact ⟨by rw [show 2+s.a=11-(d-s.a) by omega];exact x,u.le,v.le⟩
  by_cases m : d≤11
  · unfold allowed
    rw [if_neg (by omega),if_neg (by omega),if_pos m]
    exact ⟨a,b,.inl c⟩
  have u : w.1 ≤ 1 := by rw [show 11-(d-s.a)=0 by omega] at x;exact x
  have v : w.2.1 ≤ 1 := by rw [show 11-(d-1)=0 by omega] at y;exact y
  unfold allowed
  rw [if_neg (by omega),if_neg (by omega),if_neg m]
  split
  next t =>
    refine ⟨u,v,?_⟩
    change w.2.2 ≤ 1+s.b
    rw [show 11-(d-s.b-1)=s.b by omega] at z
    rw [show 1+s.b=2^s.b by cases s <;> decide]
    exact z
  next t =>
    rw [show 11-(d-s.b-1)=0 by omega] at z
    exact ⟨u,v,z⟩
#print axioms qualify
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

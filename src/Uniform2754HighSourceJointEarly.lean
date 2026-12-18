import Uniform2754HighSourceJointPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2500000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

import Alias29PinSilent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {a w : Path} {i j s k : ℕ} {x y : ℤ}
theorem afterSilent (m : markAt a w i j x) (l : j ≤ 8) (b : x < size j)
    (lo : i < s) (hi : s ≤ i+9) : event a w s = .silent := by
  obtain ⟨h,rfl⟩ : ∃ h, s=i+1+h := ⟨s-(i+1),by omega⟩
  have q : (event a w (i+1+h)).central ≠ true := by
    intro r
    rw [event,startEq] at r
    exact (ne_of_lt b) (returnCenter m (by omega) (by omega) r).2
  have t : (event a w (i+1+h)).arrival ≠ true := by
    intro r
    rw [arrivalEq] at r
    exact (ne_of_lt b) ((returnUsed m l r).resolve_right (by omega)).2
  cases e : event a w (i+1+h) <;> simp [e,Event.central,Event.arrival] at q t ⊢
def outerAt (a w : Path) (s i : ℕ) :=
  ∃ j ≤ 8, i+j ≤ 8 ∧ ∃ x, x < size j ∧ markAt a w (s+i) j x
theorem outside (m : outerAt a w s i) (hi : i<4) :
    Models a w s .dark := by
  obtain ⟨j,l,g,x,u,v⟩ := m
  refine ⟨trivial,?_⟩
  intro d hd
  change event a w (s+d) = .silent
  rcases le_or_gt d i with h|h
  · exact priorSilent v l (by omega) (by omega)
  exact afterSilent v (by omega) u (by omega) (by omega)
theorem separate (m : outerAt a w s i) (v : outerAt a w s k) (l : i<k) : False := by
  obtain ⟨j,h,_,x,b,u⟩ := m
  obtain ⟨n,e,r,y,c,d⟩ := v
  rw [show s+k=s+i+1+(k-i-1) by omega] at d
  have := (laterOuter u (by omega) b d c).1
  omega
#print axioms outside
#print axioms separate
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

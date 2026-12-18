import Alias29PinTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
def frame (w : Path) (i : ℕ) : FrameOf := ⟨Sibling w i,!(w.dir i)⟩
variable {a w : Path} {i j h : ℕ} {f : FrameOf} {x y : ℤ}
theorem fromPath (u : f.atSite j (a.site (i+j)) x)
    (v : f.atSite h (a.site (i+h)) y) (l : j ≤ h) : reaches x (h-j) y := by
  have m := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i) u (h-j)
  rw [Nat.add_sub_of_le l] at m
  obtain ⟨z,b,c,d⟩ := m
  exact ⟨z,b,c,Eq.trans d v⟩
theorem coexist (u : f.atSite j (a.site (i+j)) x)
    (v : f.atSite h (a.site (i+h)) y) : compatible x j y h := by
  rcases le_total j h with l|l
  · exact Or.inl ⟨l,fromPath u v l⟩
  exact Or.inr ⟨l,fromPath v u l⟩
theorem origin (w : Path) (i : ℕ) : (frame w i).atSite 0 (w.site (i+1)) 1 := by
  rw [w.follows]
  cases e : w.dir i <;> simp [FrameOf.atSite,frame,Sibling,e,step,orient,size,Geometry.same] <;> omega
theorem positionCone (w : Path) (i h : ℕ) :
    ∃ z, size h ≤ z ∧ z < 2*size h ∧ (frame w i).atSite h (w.site (i+1+h)) z := by
  have m := FrameOf.advanceSite (p:=unitTape w) (a:=()) (t:=i+1) (origin w i) h
  rw [Nat.zero_add] at m
  obtain ⟨z,l,u,e⟩ := m
  rw [Int.mul_one] at e
  exact ⟨_,by omega,by omega,Eq.symm e⟩
theorem alternateCone (e : AliasSite (a.site (i+1+h)) (w.site (i+1+h))) :
    ∃ z, size h ≤ z ∧ z ≤ 2*size h ∧ (frame w i).atSite h (a.site (i+1+h)) (1024+z) := by
  obtain ⟨z,l,u,t⟩ := positionCone w i h
  cases b : (frame w i).reverse <;> rcases e with e|e
  all_goals
    simp only [FrameOf.atSite,orient,b,Bool.false_eq_true,↓reduceIte,Geometry.same] at e t ⊢
    first | exact ⟨z,l,u.le,by omega⟩ | exact ⟨z+1,by omega,by omega,by omega⟩
#print axioms alternateCone
#print axioms coexist
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

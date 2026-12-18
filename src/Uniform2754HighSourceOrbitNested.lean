import Uniform2754HighSourceOrbitNoReverse
import Alias29PinNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)

theorem outerReturn (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    (d : ℕ) (endAt : i+1+d ≤ 44)
    (altHit : alt (size d) (2*size d)
      (relative (firstFrame k y i) d ((Event.path k x).site (i+1+d)))) :
    (a=.C ∧ d=s.b) ∨ ((9≤d ∧ (a=.A ∨ 10≤d)) ∧
      ∃ v : Visit (base s k y i),v.age=d ∧ v.met x) := by
  have u := descriptor s k y i a x h
  have g : generation s a ≤ 8 := by cases a <;> cases s <;> decide
  obtain ⟨z,l,b,r⟩ := altHit
  have m : (Partial.frame (Event.path k y) i).atSite d
      ((Event.path k x).site (i+1+d)) (1024+z) := r.symm
  have p := Partial.coexist (a:=Event.path k x) (i:=i+1) u.2.2 m
  rcases laterMarker g u.1 u.2.1 l b p with ⟨e,w,_⟩|⟨e,_⟩
  · obtain rfl := atRight s a w
    exact Or.inl ⟨rfl,e.symm⟩
  have q := tightRole s (firstFrame k y i) k (i+1) (d:=d)
    (r:=((Event.path k x).site (i+1+d))) (by omega) endAt (fun _ => Or.inr ⟨z,l,b,r⟩)
  exact Or.inr ⟨earliest _ q a x ⟨h,rfl⟩,⟨d,_,q⟩,rfl,rfl⟩

theorem nestedReturn (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    {r j : ℕ} {v : ℤ} (endAt : i+1+(r+1+j) ≤ 44)
    (later : Partial.markAt (Event.path k x) (Event.path k y) (i+1+r) j v)
    (outer : v < size j) :
    (a=.C ∧ r+1+j=s.b) ∨ ((9≤r+1+j ∧ (a=.A ∨ 10≤r+1+j)) ∧
      ∃ w : Visit (base s k y i),w.age=r+1+j ∧ w.met x) := by
  obtain ⟨z,l,b,q⟩ := Partial.nestedCone later outer
  exact outerReturn s k y i x a h _ endAt ⟨z,l,b,q.symm⟩
#print axioms nestedReturn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

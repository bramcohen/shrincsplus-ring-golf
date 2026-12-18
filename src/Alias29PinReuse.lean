import Alias29PinCone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {a w : Path} {i j h : ℕ} {x : ℤ}
def markAt (a w : Path) (i j : ℕ) (x : ℤ) :=
  (frame w i).marker (unitTape a) (i+1) j x ()
theorem returnAlias (m : markAt a w i j x) (l : j ≤ 8)
    (u : AliasSite (a.site (i+1+h)) (w.site (i+1+h))) :
    (j=h ∧ x=size j) ∨ (9 ≤ h ∧ (h=9 → x=0)) := by
  obtain ⟨y,b,c,v⟩ := alternateCone u
  have r := coexist (a:=a) (i:=i+1) m.2.2 v
  exact (laterMarker l m.1 m.2.1 b c r).imp_left (fun t => ⟨t.1,t.2.1⟩)
theorem returnUsed (m : markAt a w i j x) (l : j ≤ 8)
    (u : Used (unitTape a) w (i+1+h) ()) :
    (j=h ∧ x=size j) ∨ (9 ≤ h ∧ (h=9 → x=0)) :=
  returnAlias m l (usedAlias _ _ u)
theorem returnCenter (m : markAt a w i j x) (l : j ≤ 9) (d : h ≤ 9)
    (u : a.site (i+1+h)=w.site (i+1+h)) : j < h ∧ x=size j := by
  obtain ⟨z,b,c,v⟩ := positionCone w i h
  rw [←u] at v
  have p := size_mono l
  change size j ≤ 512 at p
  have lt : j < h := by
    by_contra e
    have r := fromPath (a:=a) (i:=i+1) v m.2.2 (by omega)
    have k := centeredBefore r b c
    rw [Nat.add_sub_of_le (by omega : h ≤ j)] at k
    exact centerNotMarker k p ⟨x,m.1,m.2.1,rfl⟩
  refine ⟨lt,le_antisymm m.2.1 (le_of_not_gt ?_)⟩
  intro q
  obtain ⟨n,rfl⟩ : ∃ n, h=j+(n+1) := ⟨h-j-1,by omega⟩
  have r := fromPath (a:=a) (i:=i+1) m.2.2 v lt.le
  rw [Nat.add_sub_cancel_left] at r
  exact noTarget r m.1 q (.inl d) ⟨z,b,c,rfl⟩
#print axioms returnUsed
#print axioms returnCenter
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

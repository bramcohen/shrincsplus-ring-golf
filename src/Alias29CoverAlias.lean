import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}
theorem reuse (u : f.marker p t i x a) (v : f.marker p t j y a) (l : i < j) (h : j≤10) :
  j=10 ∧ (x=0 ∨ x=size i) := by
 have e : j=10 := by
  by_contra s
  exact FrameOf.noLater u v l (by omega)
 refine ⟨e,?_⟩
 obtain ⟨d,rfl⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
 obtain ⟨z,w,_,_,lo,hi⟩ := enclosure (FrameOf.advanceSite u.2.2 (d+1)) u.1 u.2.1
  (size_pos i) (splitSize i d)
 rw [e] at hi
 change x < size i → z < 1024 at hi
 by_contra bad
 have ux := u.1
 have vx := u.2.1
 have b := lo (by omega)
 have c := hi (by omega)
 have o := v.2.1
 rw [e] at o
 change y≤1024 at o
 exact altExclusion (a:=0) (b:=1024) w (by omega) (by omega) ⟨y,v.1,o,v.2.2.symm⟩
theorem sameTime (u : f.marker p t i x a) (v : f.marker p t i y a) (h : i≤10) : x=y := by
 have e := size_mono h
 change size i ≤ 1024 at e
 unfold FrameOf.marker FrameOf.atSite Geometry.same at u v
 omega
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
